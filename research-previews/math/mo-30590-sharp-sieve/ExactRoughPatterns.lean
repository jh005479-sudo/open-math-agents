import Mathlib

namespace RoughPatterns

/-- An offset remains after deleting all multiples of primes at most B. -/
def Rough (B n : ℕ) : Prop := ∀ p, p.Prime → p ≤ B → ¬p ∣ n

/-- For each prime there is a translation surviving that prime everywhere on S. -/
def Admissible (S : Finset ℕ) : Prop := ∀ p, p.Prime → ∃ r, ∀ a ∈ S, ¬p ∣ r+a

private theorem isolated_residue {p i j : ℕ} (hi : i < p) (hj : j < p) :
    p ∣ p-i+j ↔ i=j := by
  constructor
  · rintro ⟨k,h⟩
    have hp : 0 < p := by omega
    have upper : p*k < p*2 := by omega
    have hk := (Nat.mul_lt_mul_left hp).mp upper
    have pos : k≠0 := by intro z; simp [z] at h; omega
    rw [show k=1 by omega,Nat.mul_one] at h
    omega
  · rintro rfl
    rw [Nat.sub_add_cancel hi.le]

/-- Give every absent position its own prime greater than the interval width. -/
private theorem select_residue (S : Finset ℕ) (W : ℕ) (hW : ∀ a ∈ S, a ≤ W)
    (adm : Admissible S) (q : ℕ → ℕ) (inj : Function.Injective q)
    (large : ∀ j, W < q j) (p : ℕ) (hp : p.Prime) :
    ∃ r, (∀ a ∈ S, ¬p ∣ r+a) ∧ (∀ j ≤ W, j∉S → p=q j → p ∣ r+j) := by
  classical
  by_cases assigned : ∃ j ≤ W, j∉S ∧ p=q j
  · obtain ⟨j,hj,absent,rfl⟩ := assigned
    refine ⟨q j-j,?_,?_⟩
    · intro a ha hit
      have eq := (isolated_residue (hj.trans_lt (large j)) ((hW a ha).trans_lt (large j))).mp hit
      exact absent (eq ▸ ha)
    · intro i _ _ heq
      have ji := inj heq
      subst i
      exact (isolated_residue (hj.trans_lt (large j)) (hj.trans_lt (large j))).mpr rfl
  · obtain ⟨r,safe⟩ := adm p hp
    exact ⟨r,safe,fun j hj hjS heq => False.elim (assigned ⟨j,hj,hjS,heq⟩)⟩

private theorem crt_class (L : ℕ) (r : ℕ → ℕ) :
    ∃ x, ∀ t p : ℕ, p.Prime → p ≤ L → x+t*L.factorial ≡ r p [MOD p] := by
  classical
  let P := (Finset.range (L+1)).filter Nat.Prime
  have mem (p : ℕ) : p ∈ P ↔ p.Prime ∧ p ≤ L := by simp [P, and_comm]
  have pair : Set.Pairwise (P : Set ℕ) (fun p q => Nat.Coprime p q) := by
    intro p hp q hq ne
    exact (Nat.coprime_primes ((mem p).mp hp).1 ((mem q).mp hq).1).mpr ne
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset r id P (fun p h => ((mem p).mp h).1.ne_zero) pair
  refine ⟨x,fun t p hp hL => ?_⟩
  have dvd := Nat.dvd_factorial hp.pos hL
  exact (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right dvd t)).trans (hx p ((mem p).mpr ⟨hp,hL⟩))

/-- At every sufficiently deep finite sieve, a whole arithmetic progression of
entirely composite intervals has S as its exact set of surviving positions.
The two colors can be distinguished even though every position is composite. -/
theorem exact_composite_pattern {S : Finset ℕ} (W : ℕ) (hW : ∀ a ∈ S, a ≤ W)
    (adm : Admissible S) :
    ∀ B ≥ Nat.nth Nat.Prime (2*W), ∃ x D : ℕ, 0<D ∧
      ∀ t a : ℕ, a ≤ W → (Rough B (x+t*D+a) ↔ a∈S) ∧ ¬(x+t*D+a).Prime := by
  classical
  intro B bound
  let low (j : ℕ) := Nat.nth Nat.Prime (W+j)
  let high (j : ℕ) := Nat.nth Nat.Prime (B+W+j)
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have lowInj : Function.Injective low := fun i j h => by
    have eq := mono.injective h
    omega
  have highInj : Function.Injective high := fun i j h => by
    have eq := mono.injective h
    omega
  have lowLarge (j : ℕ) : W < low j := by have h := Nat.add_two_le_nth_prime (W+j); dsimp [low]; omega
  have highLarge (j : ℕ) : B+W < high j := by have h := Nat.add_two_le_nth_prime (B+W+j); dsimp [high]; omega
  have lowBound {a : ℕ} (ha : a ≤ W) : low a ≤ B :=
    (mono.monotone (by omega : W+a ≤ 2*W)).trans bound
  have emptyAdm : Admissible ∅ := by intro p _; exact ⟨0,by simp⟩
  have chooseR (p : ℕ) : ∃ r : ℕ,
      (p.Prime → p ≤ B → ∀ a ∈ S, ¬p ∣ r+a) ∧
      (∀ a ≤ W, a∉S → p=low a → p ∣ r+a) ∧
      (∀ a ≤ W, p=high a → p ∣ r+a) := by
    by_cases hp : p.Prime
    · by_cases hB : p ≤ B
      · obtain ⟨r,hs,hl⟩ := select_residue S W hW adm low lowInj lowLarge p hp
        exact ⟨r,fun _ _ => hs,hl,fun a _ eq => by have h := highLarge a; omega⟩
      · obtain ⟨r,_,hh⟩ := select_residue ∅ W (by simp) emptyAdm high highInj
          (fun j => by have h := highLarge j; omega) p hp
        exact ⟨r,fun _ hb => False.elim (hB hb),fun a ha _ eq => by have h := lowBound ha; omega,
          fun a ha eq => hh a ha (by simp) eq⟩
    · exact ⟨0,fun pp => False.elim (hp pp),
        fun a _ _ eq => False.elim (hp (eq ▸ Nat.prime_nth_prime _)),
        fun a _ eq => False.elim (hp (eq ▸ Nat.prime_nth_prime _))⟩
  choose r hr using chooseR
  let L := high W
  let D := L.factorial
  have hD : 0<D := Nat.factorial_pos _
  obtain ⟨y,hy⟩ := crt_class L r
  let x := y+(L+1)*D
  refine ⟨x,D,hD,?_⟩
  intro t a ha
  have lift (p : ℕ) (pp : p.Prime) (pl : p ≤ L) :
      p ∣ x+t*D+a ↔ p ∣ r p+a := by
    have he := hy (L+1+t) p pp pl
    change y+(L+1+t)*D ≡ r p [MOD p] at he
    rw [Nat.add_mul,←Nat.add_assoc] at he
    exact (he.add_right a).dvd_iff (dvd_refl p)
  have hL : B < L := by have h := highLarge W; dsimp [L]; omega
  have H : high a ≤ L := mono.monotone (by omega : B+W+a ≤ B+W+W)
  have highPrime : (high a).Prime := Nat.prime_nth_prime _
  have force := (lift (high a) highPrime H).mpr ((hr _).2.2 a ha rfl)
  constructor
  · constructor
    · intro hf
      by_contra absent
      have pp : (low a).Prime := Nat.prime_nth_prime _
      exact hf (low a) pp (lowBound ha) ((lift _ pp ((lowBound ha).trans hL.le)).mpr ((hr _).2.1 a ha absent rfl))
    · intro haS p pp pB hits
      exact (hr p).1 pp pB a haS ((lift p pp (pB.trans hL.le)).mp hits)
  · intro prime
    have dge : L+1 ≤ (L+1)*D := Nat.le_mul_of_pos_right _ hD
    have small : high a < x+t*D+a := by dsimp [x]; omega
    rcases (Nat.dvd_prime prime).mp force with one | eq
    · exact highPrime.ne_one one
    · omega

/-- The converse uses a sieve deep enough to include the prime being tested. -/
theorem admissible_iff_patterns {S : Finset ℕ} (W : ℕ) (hW : ∀ a ∈ S, a ≤ W) :
    Admissible S ↔ ∃ B₀ : ℕ, ∀ B ≥ B₀, ∃ x : ℕ,
      ∀ a ≤ W, (Rough B (x+a) ↔ a∈S) ∧ ¬(x+a).Prime := by
  constructor
  · intro adm
    refine ⟨Nat.nth Nat.Prime (2*W),fun B hb => ?_⟩
    obtain ⟨x,D,_,all⟩ := exact_composite_pattern W hW adm B hb
    exact ⟨x,fun a ha => by simpa using all 0 a ha⟩
  · rintro ⟨base,h⟩ p hp
    obtain ⟨x,hx⟩ := h (max base p) (le_max_left _ _)
    exact ⟨x,fun a ha => ((hx a (hW a ha)).1.mpr ha) p hp (le_max_right _ _)⟩

end RoughPatterns

namespace RoughPatterns

/-- Every exact finite sieve pattern whose survivors are admissible persists
at all deeper cutoffs, on entire arithmetic progressions of composite blocks. -/
theorem lift_pattern {S : Finset ℕ} (W b u : ℕ) (adm : Admissible S)
    (hW : ∀ a ∈ S, a ≤ W) (seed : ∀ a ≤ W, Rough b (u+a) ↔ a∈S)
    (B : ℕ) (hb : b ≤ B) :
    ∃ x D : ℕ, 0<D ∧ ∀ t a : ℕ, a ≤ W →
      (Rough B (x+t*D+a) ↔ a∈S) ∧ ¬(x+t*D+a).Prime := by
  classical
  let high (j : ℕ) := Nat.nth Nat.Prime (B+W+j)
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have highInj : Function.Injective high := fun i j h => by
    have eq : B+W+i=B+W+j := mono.injective h
    omega
  have highLarge (j : ℕ) : B+W < high j := by have h := Nat.add_two_le_nth_prime (B+W+j); exact lt_of_lt_of_le (by omega) h
  have emptyAdm : Admissible ∅ := by intro p _; exact ⟨0,by simp⟩
  have chooseR (p : ℕ) : ∃ r, (p ≤ b → r=u) ∧
      (p.Prime → p ≤ B → ∀ a ∈ S, ¬p ∣ r+a) ∧
      (∀ a ≤ W, p=high a → p ∣ r+a) := by
    by_cases pb : p≤b
    · exact ⟨u,fun _ => rfl,fun pp _ a ha => ((seed a (hW a ha)).mpr ha) p pp pb,
        fun a _ eq => by have h := highLarge a; omega⟩
    by_cases prime : p.Prime
    · by_cases pB : p≤B
      · obtain ⟨r,hs⟩ := adm p prime
        exact ⟨r,fun h => False.elim (pb h),fun _ _ => hs,fun a _ eq => by have h := highLarge a; omega⟩
      · obtain ⟨r,_,hh⟩ := select_residue ∅ W (by simp) emptyAdm high highInj
          (fun j => by have h := highLarge j; omega) p prime
        exact ⟨r,fun h => False.elim (pb h),fun _ h => False.elim (pB h),fun a ha eq => hh a ha (by simp) eq⟩
    · exact ⟨0,fun h => False.elim (pb h),fun pp => False.elim (prime pp),
        fun a _ eq => False.elim (prime (eq ▸ Nat.prime_nth_prime _))⟩
  choose r hr using chooseR
  let L := high W
  let D := L.factorial
  have hD : 0<D := Nat.factorial_pos _
  obtain ⟨y,hy⟩ := crt_class L r
  let x := y+(L+1)*D
  refine ⟨x,D,hD,?_⟩
  intro t a ha
  have lift (p : ℕ) (pp : p.Prime) (pl : p ≤ L) :
      p ∣ x+t*D+a ↔ p ∣ r p+a := by
    have he := hy (L+1+t) p pp pl
    change y+(L+1+t)*D ≡ r p [MOD p] at he
    rw [Nat.add_mul,←Nat.add_assoc] at he
    exact (he.add_right a).dvd_iff (dvd_refl p)
  have hL : B < L := by have h := highLarge W; dsimp [L]; omega
  have H : high a ≤ L := mono.monotone (by omega : B+W+a ≤ B+W+W)
  have primeHigh : (high a).Prime := Nat.prime_nth_prime _
  have force := (lift (high a) primeHigh H).mpr ((hr _).2.2 a ha rfl)
  constructor
  · constructor
    · intro survives
      apply (seed a ha).mp
      intro p pp pb hit
      apply survives p pp (pb.trans hb)
      apply (lift p pp (pb.trans (hb.trans hL.le))).mpr
      rwa [(hr p).1 pb]
    · intro haS p pp pB hits
      exact (hr p).2.1 pp pB a haS ((lift p pp (pB.trans hL.le)).mp hits)
  · intro prime
    have dge : L+1 ≤ (L+1)*D := Nat.le_mul_of_pos_right _ hD
    have small : high a < x+t*D+a := by dsimp [x]; omega
    rcases (Nat.dvd_prime prime).mp force with one | eq
    · exact primeHigh.ne_one one
    · omega

private theorem safe_large (S : Finset ℕ) (p : ℕ) (h : S.card < p) :
    ∃ r : ℕ, ∀ a ∈ S, ¬p ∣ r+a := by
  classical
  have lt : (S.image (fun a => a%p)).card < (Finset.range p).card := by
    rw [Finset.card_range]
    exact Finset.card_image_le.trans_lt h
  obtain ⟨j,hj,miss⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  have jlt := Finset.mem_range.mp hj
  refine ⟨p-j,?_⟩
  intro a ha hit
  have he := (Nat.mod_modEq a p).add_left (p-j)
  have aj := (isolated_residue jlt (Nat.mod_lt a (by omega))).mp ((he.dvd_iff (dvd_refl p)).mpr hit)
  exact miss (Finset.mem_image.mpr ⟨a,ha,aj.symm⟩)

end RoughPatterns

/-! Arithmetic certificate for Thomas Engelsma's 460 offsets of diameter 3242,
as tabulated by the MIT narrow admissible tuples database in June 2013.
Source: https://math.mit.edu/~primegaps/tuples/admissible_460_3242.txt
The sharp cutoff and translating congruences below concern these exact offsets.
-/
namespace RoughAtlas
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def offsets : List ℕ := [0,2,6,8,12,20,26,30,32,42,48,50,56,68,72,78,90,92,96,98,102,110,116,128,
 132,138,146,152,156,158,162,176,186,198,200,210,212,216,228,230,240,242,246,252,260,266,272,278,
 282,288,300,306,308,312,320,326,336,338,342,350,366,372,378,380,386,396,398,420,422,428,432,438,
 440,450,462,470,476,482,488,492,498,506,510,512,516,518,536,546,548,558,572,576,590,600,602,606,
 618,620,638,648,650,656,662,672,690,692,702,708,716,722,726,740,746,756,762,768,776,782,792,798,
 806,810,812,818,828,840,846,858,860,866,870,872,876,882,888,890,900,912,926,930,938,942,950,956,
 960,966,968,980,986,992,1002,1008,1020,1022,1026,1040,1052,1056,1058,1062,1068,1080,1082,1086,1098,1110,1112,1118,
 1122,1142,1146,1148,1166,1170,1176,1178,1188,1190,1196,1202,1212,1220,1236,1238,1250,1260,1262,1266,1272,1278,1290,1296,
 1302,1308,1328,1332,1346,1350,1352,1356,1370,1376,1392,1400,1406,1416,1418,1428,1430,1436,1448,1458,1470,1476,1478,1488,
 1496,1500,1502,1520,1530,1532,1538,1542,1560,1566,1568,1590,1602,1608,1610,1626,1632,1638,1640,1646,1652,1656,1670,1680,
 1682,1692,1706,1712,1716,1722,1728,1730,1748,1758,1766,1770,1772,1790,1796,1800,1806,1812,1818,1826,1832,1836,1838,1848,
 1850,1862,1866,1868,1878,1880,1892,1896,1898,1902,1910,1916,1926,1932,1938,1940,1946,1962,1980,1982,1988,1992,2000,2006,
 2016,2022,2028,2036,2046,2048,2060,2066,2070,2072,2076,2078,2088,2100,2102,2108,2112,2120,2130,2132,2148,2178,2186,2190,
 2192,2198,2202,2210,2226,2240,2252,2256,2258,2268,2280,2286,2310,2312,2316,2318,2336,2342,2352,2358,2360,2366,2372,2388,
 2396,2400,2406,2408,2412,2430,2438,2442,2450,2456,2462,2468,2478,2486,2490,2492,2496,2508,2510,2522,2528,2538,2552,2562,
 2570,2576,2580,2582,2592,2598,2606,2616,2618,2622,2630,2640,2648,2652,2658,2660,2666,2676,2682,2690,2696,2706,2708,2718,
 2720,2732,2736,2742,2750,2756,2760,2762,2778,2786,2790,2798,2808,2820,2822,2826,2828,2850,2856,2858,2862,2868,2882,2888,
 2892,2900,2910,2912,2918,2928,2930,2940,2952,2958,2966,2970,2972,2982,2990,2996,3002,3018,3036,3042,3050,3056,3060,3066,
 3072,3080,3086,3092,3098,3102,3108,3110,3122,3126,3128,3138,3152,3158,3168,3170,3176,3186,3192,3198,3200,3210,3212,3218,
 3222,3236,3240,3242]
def start : ℕ := 2074926542037785663910426555258137765613331601
private def shifts : Array ℕ := #[0,0,1,2,0,1,0,4,0,0,0,6,0,3,0,0,0,16,0,10,0,0,0,12,
 0,0,0,0,0,25,0,16,0,0,0,0,0,3,0,0,0,37,0,22,0,0,0,24,
 0,0,0,0,0,9,0,0,0,0,0,30,0,22,0,0,0,0,0,34,0,0,0,36,
 0,34,0,0,0,0,0,40,0,0,0,42,0,0,0,0,0,38,0,0,0,0,0,0,
 0,69,0,0,0,76,0,52,0,0,0,54,0,76,0,0,0,100,0,0,0,0,0,0,
 0,0,0,0,0,0,0,64,0,0,0,66,0,0,0,0,0,1,0,4,0,0,0,0,
 0,0,0,0,0,85,0,76,0,0,0,0,0,24,0,0,0,0,0,82,0,0,0,84,
 0,0,0,0,0,66,0,0,0,0,0,90,0,13,0,0,0,0,0,0,0,0,0,19,
 0,18,0,0,0,13,0,31,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,
 0,0,0,0,0,0,0,9,0,0,0,3,0,2,0,0,0,8,0,0,0,0,0,22,
 0,19,0,0,0,0,0,0,0,0,0,15,0,0,0,0,0,14,0,0,0,0,0,6,
 0,0,0,0,0,11,0,8,0,0,0,0,0,2,0,0,0,10,0,7,0,0,0,0,
 0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,14,
 0,3,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,
 0,4,0,0,0,0,0,0,0,0,0,3,0,9,0,0,0,5,0,0,0,0,0,1,
 0,0,0,0,0,0,0,2,0,0,0,0,0,8,0,0,0,0,0,4,0,0,0,6,
 0,0,0,0,0,6,0,0,0,0,0,0,0,4,0,0,0,11,0,0,0,0,0,0,
 0,2,0,0,0,0,0,0,0,0,0,1,0,6,0,0,0,0,0,0,0,0,0,1,
 0,7,0,0,0,0,0,10,0,0,0,7,0,0,0,0,0,2,0,0,0,0,0,0,
 0,3,0,0,0]
private def representatives : Array ℕ := #[0,0,0,0,0,2,0,12,0,0,0,8,0,0,0,0,0,20,0,0,0,0,0,56,
 0,0,0,0,0,32,0,56,0,0,0,0,0,2,0,0,0,6,0,20,0,0,0,72,
 0,0,0,0,0,210,0,0,0,0,0,420,0,506,0,0,0,0,0,8,0,0,0,488,
 0,606,0,0,0,0,0,692,0,0,0,320,0,0,0,0,0,1838,0,0,0,0,0,0,
 0,512,0,0,0,68,0,246,0,0,0,198,0,828,0,0,0]

theorem card_offsets : offsets.toFinset.card=460 := by
  have chain : offsets.IsChain (· < ·) := by decide +kernel
  have nodup : offsets.Nodup := (List.isChain_iff_pairwise.mp chain).imp (fun h => Nat.ne_of_lt h)
  rw [List.toFinset_card_of_nodup nodup]
  decide +kernel

theorem in_window : ∀ a ∈ offsets, a≤3242 := by
  have h : offsets.all (fun x => decide (x≤3242))=true := by decide +kernel
  simpa using h


private def SafeAt (p : ℕ) := p.Prime →
    offsets.all (fun x => (shifts[p]!+x)%p != 0)=true
private instance (p : ℕ) : Decidable (SafeAt p) := by unfold SafeAt; infer_instance

private def Window (lo n : ℕ) (Q : ℕ → Prop) := ∀ j, lo≤j → j<lo+n → Q j

private theorem window_fin {lo n : ℕ} {Q : ℕ → Prop}
    (h : ∀ i : Fin n, Q (lo+i.val)) : Window lo n Q := by
  intro j lb ub
  have val := h ⟨j-lo,by omega⟩
  rwa [show lo+(j-lo)=j by omega] at val

private theorem window_append {lo m n : ℕ} {Q : ℕ → Prop}
    (h : Window lo m Q) (k : Window (lo+m) n Q) : Window lo (m+n) Q := by
  intro j lb ub
  by_cases small : j<lo+m
  · exact h j lb small
  · exact k j (by omega) (by omega)

private theorem safe_0 : Window 0 8 SafeAt := window_fin (lo:=0) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_8 : Window 8 8 SafeAt := window_fin (lo:=8) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_16 : Window 16 8 SafeAt := window_fin (lo:=16) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_24 : Window 24 8 SafeAt := window_fin (lo:=24) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_32 : Window 32 8 SafeAt := window_fin (lo:=32) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_40 : Window 40 8 SafeAt := window_fin (lo:=40) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_48 : Window 48 8 SafeAt := window_fin (lo:=48) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_56 : Window 56 8 SafeAt := window_fin (lo:=56) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_64 : Window 64 8 SafeAt := window_fin (lo:=64) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_72 : Window 72 8 SafeAt := window_fin (lo:=72) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_80 : Window 80 8 SafeAt := window_fin (lo:=80) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_88 : Window 88 8 SafeAt := window_fin (lo:=88) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_96 : Window 96 8 SafeAt := window_fin (lo:=96) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_104 : Window 104 8 SafeAt := window_fin (lo:=104) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_112 : Window 112 8 SafeAt := window_fin (lo:=112) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_120 : Window 120 8 SafeAt := window_fin (lo:=120) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_128 : Window 128 8 SafeAt := window_fin (lo:=128) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_136 : Window 136 8 SafeAt := window_fin (lo:=136) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_144 : Window 144 8 SafeAt := window_fin (lo:=144) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_152 : Window 152 8 SafeAt := window_fin (lo:=152) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_160 : Window 160 8 SafeAt := window_fin (lo:=160) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_168 : Window 168 8 SafeAt := window_fin (lo:=168) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_176 : Window 176 8 SafeAt := window_fin (lo:=176) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_184 : Window 184 8 SafeAt := window_fin (lo:=184) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_192 : Window 192 8 SafeAt := window_fin (lo:=192) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_200 : Window 200 8 SafeAt := window_fin (lo:=200) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_208 : Window 208 8 SafeAt := window_fin (lo:=208) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_216 : Window 216 8 SafeAt := window_fin (lo:=216) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_224 : Window 224 8 SafeAt := window_fin (lo:=224) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_232 : Window 232 8 SafeAt := window_fin (lo:=232) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_240 : Window 240 8 SafeAt := window_fin (lo:=240) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_248 : Window 248 8 SafeAt := window_fin (lo:=248) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_256 : Window 256 8 SafeAt := window_fin (lo:=256) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_264 : Window 264 8 SafeAt := window_fin (lo:=264) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_272 : Window 272 8 SafeAt := window_fin (lo:=272) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_280 : Window 280 8 SafeAt := window_fin (lo:=280) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_288 : Window 288 8 SafeAt := window_fin (lo:=288) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_296 : Window 296 8 SafeAt := window_fin (lo:=296) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_304 : Window 304 8 SafeAt := window_fin (lo:=304) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_312 : Window 312 8 SafeAt := window_fin (lo:=312) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_320 : Window 320 8 SafeAt := window_fin (lo:=320) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_328 : Window 328 8 SafeAt := window_fin (lo:=328) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_336 : Window 336 8 SafeAt := window_fin (lo:=336) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_344 : Window 344 8 SafeAt := window_fin (lo:=344) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_352 : Window 352 8 SafeAt := window_fin (lo:=352) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_360 : Window 360 8 SafeAt := window_fin (lo:=360) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_368 : Window 368 8 SafeAt := window_fin (lo:=368) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_376 : Window 376 8 SafeAt := window_fin (lo:=376) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_384 : Window 384 8 SafeAt := window_fin (lo:=384) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_392 : Window 392 8 SafeAt := window_fin (lo:=392) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_400 : Window 400 8 SafeAt := window_fin (lo:=400) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_408 : Window 408 8 SafeAt := window_fin (lo:=408) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_416 : Window 416 8 SafeAt := window_fin (lo:=416) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_424 : Window 424 8 SafeAt := window_fin (lo:=424) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_432 : Window 432 8 SafeAt := window_fin (lo:=432) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_440 : Window 440 8 SafeAt := window_fin (lo:=440) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_448 : Window 448 8 SafeAt := window_fin (lo:=448) (n:=8) (Q:=SafeAt) (by decide +kernel)

private theorem safe_456 : Window 456 5 SafeAt := window_fin (lo:=456) (n:=5) (Q:=SafeAt) (by decide +kernel)
private theorem safe_8_24 : Window 8 16 SafeAt := window_append (lo:=8) (m:=8) (n:=8) safe_8 safe_16
private theorem safe_0_24 : Window 0 24 SafeAt := window_append (lo:=0) (m:=8) (n:=16) safe_0 safe_8_24
private theorem safe_24_40 : Window 24 16 SafeAt := window_append (lo:=24) (m:=8) (n:=8) safe_24 safe_32
private theorem safe_40_56 : Window 40 16 SafeAt := window_append (lo:=40) (m:=8) (n:=8) safe_40 safe_48
private theorem safe_24_56 : Window 24 32 SafeAt := window_append (lo:=24) (m:=16) (n:=16) safe_24_40 safe_40_56
private theorem safe_0_56 : Window 0 56 SafeAt := window_append (lo:=0) (m:=24) (n:=32) safe_0_24 safe_24_56
private theorem safe_64_80 : Window 64 16 SafeAt := window_append (lo:=64) (m:=8) (n:=8) safe_64 safe_72
private theorem safe_56_80 : Window 56 24 SafeAt := window_append (lo:=56) (m:=8) (n:=16) safe_56 safe_64_80
private theorem safe_80_96 : Window 80 16 SafeAt := window_append (lo:=80) (m:=8) (n:=8) safe_80 safe_88
private theorem safe_96_112 : Window 96 16 SafeAt := window_append (lo:=96) (m:=8) (n:=8) safe_96 safe_104
private theorem safe_80_112 : Window 80 32 SafeAt := window_append (lo:=80) (m:=16) (n:=16) safe_80_96 safe_96_112
private theorem safe_56_112 : Window 56 56 SafeAt := window_append (lo:=56) (m:=24) (n:=32) safe_56_80 safe_80_112
private theorem safe_0_112 : Window 0 112 SafeAt := window_append (lo:=0) (m:=56) (n:=56) safe_0_56 safe_56_112
private theorem safe_120_136 : Window 120 16 SafeAt := window_append (lo:=120) (m:=8) (n:=8) safe_120 safe_128
private theorem safe_112_136 : Window 112 24 SafeAt := window_append (lo:=112) (m:=8) (n:=16) safe_112 safe_120_136
private theorem safe_136_152 : Window 136 16 SafeAt := window_append (lo:=136) (m:=8) (n:=8) safe_136 safe_144
private theorem safe_152_168 : Window 152 16 SafeAt := window_append (lo:=152) (m:=8) (n:=8) safe_152 safe_160
private theorem safe_136_168 : Window 136 32 SafeAt := window_append (lo:=136) (m:=16) (n:=16) safe_136_152 safe_152_168
private theorem safe_112_168 : Window 112 56 SafeAt := window_append (lo:=112) (m:=24) (n:=32) safe_112_136 safe_136_168
private theorem safe_168_184 : Window 168 16 SafeAt := window_append (lo:=168) (m:=8) (n:=8) safe_168 safe_176
private theorem safe_184_200 : Window 184 16 SafeAt := window_append (lo:=184) (m:=8) (n:=8) safe_184 safe_192
private theorem safe_168_200 : Window 168 32 SafeAt := window_append (lo:=168) (m:=16) (n:=16) safe_168_184 safe_184_200
private theorem safe_200_216 : Window 200 16 SafeAt := window_append (lo:=200) (m:=8) (n:=8) safe_200 safe_208
private theorem safe_216_232 : Window 216 16 SafeAt := window_append (lo:=216) (m:=8) (n:=8) safe_216 safe_224
private theorem safe_200_232 : Window 200 32 SafeAt := window_append (lo:=200) (m:=16) (n:=16) safe_200_216 safe_216_232
private theorem safe_168_232 : Window 168 64 SafeAt := window_append (lo:=168) (m:=32) (n:=32) safe_168_200 safe_200_232
private theorem safe_112_232 : Window 112 120 SafeAt := window_append (lo:=112) (m:=56) (n:=64) safe_112_168 safe_168_232
private theorem safe_0_232 : Window 0 232 SafeAt := window_append (lo:=0) (m:=112) (n:=120) safe_0_112 safe_112_232
private theorem safe_240_256 : Window 240 16 SafeAt := window_append (lo:=240) (m:=8) (n:=8) safe_240 safe_248
private theorem safe_232_256 : Window 232 24 SafeAt := window_append (lo:=232) (m:=8) (n:=16) safe_232 safe_240_256
private theorem safe_256_272 : Window 256 16 SafeAt := window_append (lo:=256) (m:=8) (n:=8) safe_256 safe_264
private theorem safe_272_288 : Window 272 16 SafeAt := window_append (lo:=272) (m:=8) (n:=8) safe_272 safe_280
private theorem safe_256_288 : Window 256 32 SafeAt := window_append (lo:=256) (m:=16) (n:=16) safe_256_272 safe_272_288
private theorem safe_232_288 : Window 232 56 SafeAt := window_append (lo:=232) (m:=24) (n:=32) safe_232_256 safe_256_288
private theorem safe_296_312 : Window 296 16 SafeAt := window_append (lo:=296) (m:=8) (n:=8) safe_296 safe_304
private theorem safe_288_312 : Window 288 24 SafeAt := window_append (lo:=288) (m:=8) (n:=16) safe_288 safe_296_312
private theorem safe_312_328 : Window 312 16 SafeAt := window_append (lo:=312) (m:=8) (n:=8) safe_312 safe_320
private theorem safe_328_344 : Window 328 16 SafeAt := window_append (lo:=328) (m:=8) (n:=8) safe_328 safe_336
private theorem safe_312_344 : Window 312 32 SafeAt := window_append (lo:=312) (m:=16) (n:=16) safe_312_328 safe_328_344
private theorem safe_288_344 : Window 288 56 SafeAt := window_append (lo:=288) (m:=24) (n:=32) safe_288_312 safe_312_344
private theorem safe_232_344 : Window 232 112 SafeAt := window_append (lo:=232) (m:=56) (n:=56) safe_232_288 safe_288_344
private theorem safe_352_368 : Window 352 16 SafeAt := window_append (lo:=352) (m:=8) (n:=8) safe_352 safe_360
private theorem safe_344_368 : Window 344 24 SafeAt := window_append (lo:=344) (m:=8) (n:=16) safe_344 safe_352_368
private theorem safe_368_384 : Window 368 16 SafeAt := window_append (lo:=368) (m:=8) (n:=8) safe_368 safe_376
private theorem safe_384_400 : Window 384 16 SafeAt := window_append (lo:=384) (m:=8) (n:=8) safe_384 safe_392
private theorem safe_368_400 : Window 368 32 SafeAt := window_append (lo:=368) (m:=16) (n:=16) safe_368_384 safe_384_400
private theorem safe_344_400 : Window 344 56 SafeAt := window_append (lo:=344) (m:=24) (n:=32) safe_344_368 safe_368_400
private theorem safe_400_416 : Window 400 16 SafeAt := window_append (lo:=400) (m:=8) (n:=8) safe_400 safe_408
private theorem safe_416_432 : Window 416 16 SafeAt := window_append (lo:=416) (m:=8) (n:=8) safe_416 safe_424
private theorem safe_400_432 : Window 400 32 SafeAt := window_append (lo:=400) (m:=16) (n:=16) safe_400_416 safe_416_432
private theorem safe_432_448 : Window 432 16 SafeAt := window_append (lo:=432) (m:=8) (n:=8) safe_432 safe_440
private theorem safe_448_461 : Window 448 13 SafeAt := window_append (lo:=448) (m:=8) (n:=5) safe_448 safe_456
private theorem safe_432_461 : Window 432 29 SafeAt := window_append (lo:=432) (m:=16) (n:=13) safe_432_448 safe_448_461
private theorem safe_400_461 : Window 400 61 SafeAt := window_append (lo:=400) (m:=32) (n:=29) safe_400_432 safe_432_461
private theorem safe_344_461 : Window 344 117 SafeAt := window_append (lo:=344) (m:=56) (n:=61) safe_344_400 safe_400_461
private theorem safe_232_461 : Window 232 229 SafeAt := window_append (lo:=232) (m:=112) (n:=117) safe_232_344 safe_344_461
private theorem safe_0_461 : Window 0 461 SafeAt := window_append (lo:=0) (m:=232) (n:=229) safe_0_232 safe_232_461

private theorem finite_shifts : ∀ i : Fin 461, SafeAt i.val := fun i =>
    safe_0_461 i.val (Nat.zero_le _) i.isLt
theorem safe_small (p : ℕ) (prime : p.Prime) (small : p≤460) :
    ∃ r : ℕ, ∀ a ∈ offsets, ¬p ∣ r+a := by
  have vals := List.all_eq_true.mp (finite_shifts ⟨p,by omega⟩ prime)
  refine ⟨shifts[p]!,?_⟩
  intro a ha hit
  have h := vals a ha
  simp [Nat.mod_eq_zero_of_dvd hit] at h


private def RepAt (p : ℕ) := p.Prime →
    representatives[p]! ∈ offsets ∧ representatives[p]!%p=1482%p
private instance (p : ℕ) : Decidable (RepAt p) := by unfold RepAt; infer_instance

private theorem rep_0 : Window 0 8 RepAt := window_fin (lo:=0) (n:=8) (Q:=RepAt) (by decide +kernel)

private theorem rep_8 : Window 8 8 RepAt := window_fin (lo:=8) (n:=8) (Q:=RepAt) (by decide +kernel)

private theorem rep_16 : Window 16 8 RepAt := window_fin (lo:=16) (n:=8) (Q:=RepAt) (by decide +kernel)

private theorem rep_24 : Window 24 8 RepAt := window_fin (lo:=24) (n:=8) (Q:=RepAt) (by decide +kernel)

private theorem rep_32 : Window 32 8 RepAt := window_fin (lo:=32) (n:=8) (Q:=RepAt) (by decide +kernel)

private theorem rep_40 : Window 40 8 RepAt := window_fin (lo:=40) (n:=8) (Q:=RepAt) (by decide +kernel)

private theorem rep_48 : Window 48 8 RepAt := window_fin (lo:=48) (n:=8) (Q:=RepAt) (by decide +kernel)

private theorem rep_56 : Window 56 8 RepAt := window_fin (lo:=56) (n:=8) (Q:=RepAt) (by decide +kernel)

private theorem rep_64 : Window 64 8 RepAt := window_fin (lo:=64) (n:=8) (Q:=RepAt) (by decide +kernel)

private theorem rep_72 : Window 72 8 RepAt := window_fin (lo:=72) (n:=8) (Q:=RepAt) (by decide +kernel)

private theorem rep_80 : Window 80 8 RepAt := window_fin (lo:=80) (n:=8) (Q:=RepAt) (by decide +kernel)

private theorem rep_88 : Window 88 8 RepAt := window_fin (lo:=88) (n:=8) (Q:=RepAt) (by decide +kernel)

private theorem rep_96 : Window 96 8 RepAt := window_fin (lo:=96) (n:=8) (Q:=RepAt) (by decide +kernel)

private theorem rep_104 : Window 104 8 RepAt := window_fin (lo:=104) (n:=8) (Q:=RepAt) (by decide +kernel)

private theorem rep_112 : Window 112 1 RepAt := window_fin (lo:=112) (n:=1) (Q:=RepAt) (by decide +kernel)
private theorem rep_8_24 : Window 8 16 RepAt := window_append (lo:=8) (m:=8) (n:=8) rep_8 rep_16
private theorem rep_0_24 : Window 0 24 RepAt := window_append (lo:=0) (m:=8) (n:=16) rep_0 rep_8_24
private theorem rep_24_40 : Window 24 16 RepAt := window_append (lo:=24) (m:=8) (n:=8) rep_24 rep_32
private theorem rep_40_56 : Window 40 16 RepAt := window_append (lo:=40) (m:=8) (n:=8) rep_40 rep_48
private theorem rep_24_56 : Window 24 32 RepAt := window_append (lo:=24) (m:=16) (n:=16) rep_24_40 rep_40_56
private theorem rep_0_56 : Window 0 56 RepAt := window_append (lo:=0) (m:=24) (n:=32) rep_0_24 rep_24_56
private theorem rep_56_72 : Window 56 16 RepAt := window_append (lo:=56) (m:=8) (n:=8) rep_56 rep_64
private theorem rep_72_88 : Window 72 16 RepAt := window_append (lo:=72) (m:=8) (n:=8) rep_72 rep_80
private theorem rep_56_88 : Window 56 32 RepAt := window_append (lo:=56) (m:=16) (n:=16) rep_56_72 rep_72_88
private theorem rep_88_104 : Window 88 16 RepAt := window_append (lo:=88) (m:=8) (n:=8) rep_88 rep_96
private theorem rep_104_113 : Window 104 9 RepAt := window_append (lo:=104) (m:=8) (n:=1) rep_104 rep_112
private theorem rep_88_113 : Window 88 25 RepAt := window_append (lo:=88) (m:=16) (n:=9) rep_88_104 rep_104_113
private theorem rep_56_113 : Window 56 57 RepAt := window_append (lo:=56) (m:=32) (n:=25) rep_56_88 rep_88_113
private theorem rep_0_113 : Window 0 113 RepAt := window_append (lo:=0) (m:=56) (n:=57) rep_0_56 rep_56_113

private theorem representatives_work : ∀ i : Fin 113, RepAt i.val := fun i => rep_0_113 i.val (Nat.zero_le _) i.isLt
theorem protected_offset (p : ℕ) (prime : p.Prime) (small : p<113) :
    ∃ a ∈ offsets, a ≡ 1482 [MOD p] := by
  exact ⟨_,representatives_work ⟨p,small⟩ prime⟩

theorem misses_1482 : 1482∉offsets := by decide +kernel


private theorem primorial_check : primorial 113=31610054640417607788145206291543662493274686990 := by decide +kernel
private def live (n : ℕ) := (start+n).gcd 31610054640417607788145206291543662493274686990 == 1

private theorem join_filters {lo m n : ℕ} {xs ys : List ℕ}
    (left : (List.range' lo m).filter live=xs)
    (right : (List.range' (lo+m) n).filter live=ys) :
    (List.range' lo (m+n)).filter live=xs++ys := by
  have split : List.range' lo m ++ List.range' (lo+m) n = List.range' lo (m+n) := by
    exact List.range'_append_1
  rw [←split,List.filter_append,left,right]
private def sieve_0_25_digits : List ℕ := [0,2,6,8,12,20]
private theorem sieve_0_25 : (List.range' 0 25).filter live = sieve_0_25_digits := by decide +kernel
private def sieve_25_50_digits : List ℕ := [26,30,32,42,48]
private theorem sieve_25_50 : (List.range' 25 25).filter live = sieve_25_50_digits := by decide +kernel
private def sieve_0_50_digits : List ℕ := sieve_0_25_digits++sieve_25_50_digits
private theorem sieve_0_50 : (List.range' 0 50).filter live = sieve_0_50_digits := join_filters (lo:=0) (m:=25) (n:=25) sieve_0_25 sieve_25_50
private def sieve_50_75_digits : List ℕ := [50,56,68,72]
private theorem sieve_50_75 : (List.range' 50 25).filter live = sieve_50_75_digits := by decide +kernel
private def sieve_75_101_digits : List ℕ := [78,90,92,96,98]
private theorem sieve_75_101 : (List.range' 75 26).filter live = sieve_75_101_digits := by decide +kernel
private def sieve_50_101_digits : List ℕ := sieve_50_75_digits++sieve_75_101_digits
private theorem sieve_50_101 : (List.range' 50 51).filter live = sieve_50_101_digits := join_filters (lo:=50) (m:=25) (n:=26) sieve_50_75 sieve_75_101
private def sieve_0_101_digits : List ℕ := sieve_0_50_digits++sieve_50_101_digits
private theorem sieve_0_101 : (List.range' 0 101).filter live = sieve_0_101_digits := join_filters (lo:=0) (m:=50) (n:=51) sieve_0_50 sieve_50_101
private def sieve_101_126_digits : List ℕ := [102,110,116]
private theorem sieve_101_126 : (List.range' 101 25).filter live = sieve_101_126_digits := by decide +kernel
private def sieve_126_151_digits : List ℕ := [128,132,138,146]
private theorem sieve_126_151 : (List.range' 126 25).filter live = sieve_126_151_digits := by decide +kernel
private def sieve_101_151_digits : List ℕ := sieve_101_126_digits++sieve_126_151_digits
private theorem sieve_101_151 : (List.range' 101 50).filter live = sieve_101_151_digits := join_filters (lo:=101) (m:=25) (n:=25) sieve_101_126 sieve_126_151
private def sieve_151_176_digits : List ℕ := [152,156,158,162]
private theorem sieve_151_176 : (List.range' 151 25).filter live = sieve_151_176_digits := by decide +kernel
private def sieve_176_202_digits : List ℕ := [176,186,198,200]
private theorem sieve_176_202 : (List.range' 176 26).filter live = sieve_176_202_digits := by decide +kernel
private def sieve_151_202_digits : List ℕ := sieve_151_176_digits++sieve_176_202_digits
private theorem sieve_151_202 : (List.range' 151 51).filter live = sieve_151_202_digits := join_filters (lo:=151) (m:=25) (n:=26) sieve_151_176 sieve_176_202
private def sieve_101_202_digits : List ℕ := sieve_101_151_digits++sieve_151_202_digits
private theorem sieve_101_202 : (List.range' 101 101).filter live = sieve_101_202_digits := join_filters (lo:=101) (m:=50) (n:=51) sieve_101_151 sieve_151_202
private def sieve_0_202_digits : List ℕ := sieve_0_101_digits++sieve_101_202_digits
private theorem sieve_0_202 : (List.range' 0 202).filter live = sieve_0_202_digits := join_filters (lo:=0) (m:=101) (n:=101) sieve_0_101 sieve_101_202
private def sieve_202_227_digits : List ℕ := [210,212,216]
private theorem sieve_202_227 : (List.range' 202 25).filter live = sieve_202_227_digits := by decide +kernel
private def sieve_227_252_digits : List ℕ := [228,230,240,242,246]
private theorem sieve_227_252 : (List.range' 227 25).filter live = sieve_227_252_digits := by decide +kernel
private def sieve_202_252_digits : List ℕ := sieve_202_227_digits++sieve_227_252_digits
private theorem sieve_202_252 : (List.range' 202 50).filter live = sieve_202_252_digits := join_filters (lo:=202) (m:=25) (n:=25) sieve_202_227 sieve_227_252
private def sieve_252_277_digits : List ℕ := [252,260,266,272]
private theorem sieve_252_277 : (List.range' 252 25).filter live = sieve_252_277_digits := by decide +kernel
private def sieve_277_303_digits : List ℕ := [278,282,288,300]
private theorem sieve_277_303 : (List.range' 277 26).filter live = sieve_277_303_digits := by decide +kernel
private def sieve_252_303_digits : List ℕ := sieve_252_277_digits++sieve_277_303_digits
private theorem sieve_252_303 : (List.range' 252 51).filter live = sieve_252_303_digits := join_filters (lo:=252) (m:=25) (n:=26) sieve_252_277 sieve_277_303
private def sieve_202_303_digits : List ℕ := sieve_202_252_digits++sieve_252_303_digits
private theorem sieve_202_303 : (List.range' 202 101).filter live = sieve_202_303_digits := join_filters (lo:=202) (m:=50) (n:=51) sieve_202_252 sieve_252_303
private def sieve_303_328_digits : List ℕ := [306,308,312,320,326]
private theorem sieve_303_328 : (List.range' 303 25).filter live = sieve_303_328_digits := by decide +kernel
private def sieve_328_354_digits : List ℕ := [336,338,342,350]
private theorem sieve_328_354 : (List.range' 328 26).filter live = sieve_328_354_digits := by decide +kernel
private def sieve_303_354_digits : List ℕ := sieve_303_328_digits++sieve_328_354_digits
private theorem sieve_303_354 : (List.range' 303 51).filter live = sieve_303_354_digits := join_filters (lo:=303) (m:=25) (n:=26) sieve_303_328 sieve_328_354
private def sieve_354_379_digits : List ℕ := [366,372,378]
private theorem sieve_354_379 : (List.range' 354 25).filter live = sieve_354_379_digits := by decide +kernel
private def sieve_379_405_digits : List ℕ := [380,386,396,398]
private theorem sieve_379_405 : (List.range' 379 26).filter live = sieve_379_405_digits := by decide +kernel
private def sieve_354_405_digits : List ℕ := sieve_354_379_digits++sieve_379_405_digits
private theorem sieve_354_405 : (List.range' 354 51).filter live = sieve_354_405_digits := join_filters (lo:=354) (m:=25) (n:=26) sieve_354_379 sieve_379_405
private def sieve_303_405_digits : List ℕ := sieve_303_354_digits++sieve_354_405_digits
private theorem sieve_303_405 : (List.range' 303 102).filter live = sieve_303_405_digits := join_filters (lo:=303) (m:=51) (n:=51) sieve_303_354 sieve_354_405
private def sieve_202_405_digits : List ℕ := sieve_202_303_digits++sieve_303_405_digits
private theorem sieve_202_405 : (List.range' 202 203).filter live = sieve_202_405_digits := join_filters (lo:=202) (m:=101) (n:=102) sieve_202_303 sieve_303_405
private def sieve_0_405_digits : List ℕ := sieve_0_202_digits++sieve_202_405_digits
private theorem sieve_0_405 : (List.range' 0 405).filter live = sieve_0_405_digits := join_filters (lo:=0) (m:=202) (n:=203) sieve_0_202 sieve_202_405
private def sieve_405_430_digits : List ℕ := [420,422,428]
private theorem sieve_405_430 : (List.range' 405 25).filter live = sieve_405_430_digits := by decide +kernel
private def sieve_430_455_digits : List ℕ := [432,438,440,450]
private theorem sieve_430_455 : (List.range' 430 25).filter live = sieve_430_455_digits := by decide +kernel
private def sieve_405_455_digits : List ℕ := sieve_405_430_digits++sieve_430_455_digits
private theorem sieve_405_455 : (List.range' 405 50).filter live = sieve_405_455_digits := join_filters (lo:=405) (m:=25) (n:=25) sieve_405_430 sieve_430_455
private def sieve_455_480_digits : List ℕ := [462,470,476]
private theorem sieve_455_480 : (List.range' 455 25).filter live = sieve_455_480_digits := by decide +kernel
private def sieve_480_506_digits : List ℕ := [482,488,492,498]
private theorem sieve_480_506 : (List.range' 480 26).filter live = sieve_480_506_digits := by decide +kernel
private def sieve_455_506_digits : List ℕ := sieve_455_480_digits++sieve_480_506_digits
private theorem sieve_455_506 : (List.range' 455 51).filter live = sieve_455_506_digits := join_filters (lo:=455) (m:=25) (n:=26) sieve_455_480 sieve_480_506
private def sieve_405_506_digits : List ℕ := sieve_405_455_digits++sieve_455_506_digits
private theorem sieve_405_506 : (List.range' 405 101).filter live = sieve_405_506_digits := join_filters (lo:=405) (m:=50) (n:=51) sieve_405_455 sieve_455_506
private def sieve_506_531_digits : List ℕ := [506,510,512,516,518]
private theorem sieve_506_531 : (List.range' 506 25).filter live = sieve_506_531_digits := by decide +kernel
private def sieve_531_556_digits : List ℕ := [536,546,548]
private theorem sieve_531_556 : (List.range' 531 25).filter live = sieve_531_556_digits := by decide +kernel
private def sieve_506_556_digits : List ℕ := sieve_506_531_digits++sieve_531_556_digits
private theorem sieve_506_556 : (List.range' 506 50).filter live = sieve_506_556_digits := join_filters (lo:=506) (m:=25) (n:=25) sieve_506_531 sieve_531_556
private def sieve_556_581_digits : List ℕ := [558,572,576]
private theorem sieve_556_581 : (List.range' 556 25).filter live = sieve_556_581_digits := by decide +kernel
private def sieve_581_607_digits : List ℕ := [590,600,602,606]
private theorem sieve_581_607 : (List.range' 581 26).filter live = sieve_581_607_digits := by decide +kernel
private def sieve_556_607_digits : List ℕ := sieve_556_581_digits++sieve_581_607_digits
private theorem sieve_556_607 : (List.range' 556 51).filter live = sieve_556_607_digits := join_filters (lo:=556) (m:=25) (n:=26) sieve_556_581 sieve_581_607
private def sieve_506_607_digits : List ℕ := sieve_506_556_digits++sieve_556_607_digits
private theorem sieve_506_607 : (List.range' 506 101).filter live = sieve_506_607_digits := join_filters (lo:=506) (m:=50) (n:=51) sieve_506_556 sieve_556_607
private def sieve_405_607_digits : List ℕ := sieve_405_506_digits++sieve_506_607_digits
private theorem sieve_405_607 : (List.range' 405 202).filter live = sieve_405_607_digits := join_filters (lo:=405) (m:=101) (n:=101) sieve_405_506 sieve_506_607
private def sieve_607_632_digits : List ℕ := [618,620]
private theorem sieve_607_632 : (List.range' 607 25).filter live = sieve_607_632_digits := by decide +kernel
private def sieve_632_657_digits : List ℕ := [638,648,650,656]
private theorem sieve_632_657 : (List.range' 632 25).filter live = sieve_632_657_digits := by decide +kernel
private def sieve_607_657_digits : List ℕ := sieve_607_632_digits++sieve_632_657_digits
private theorem sieve_607_657 : (List.range' 607 50).filter live = sieve_607_657_digits := join_filters (lo:=607) (m:=25) (n:=25) sieve_607_632 sieve_632_657
private def sieve_657_682_digits : List ℕ := [662,672]
private theorem sieve_657_682 : (List.range' 657 25).filter live = sieve_657_682_digits := by decide +kernel
private def sieve_682_708_digits : List ℕ := [690,692,702]
private theorem sieve_682_708 : (List.range' 682 26).filter live = sieve_682_708_digits := by decide +kernel
private def sieve_657_708_digits : List ℕ := sieve_657_682_digits++sieve_682_708_digits
private theorem sieve_657_708 : (List.range' 657 51).filter live = sieve_657_708_digits := join_filters (lo:=657) (m:=25) (n:=26) sieve_657_682 sieve_682_708
private def sieve_607_708_digits : List ℕ := sieve_607_657_digits++sieve_657_708_digits
private theorem sieve_607_708 : (List.range' 607 101).filter live = sieve_607_708_digits := join_filters (lo:=607) (m:=50) (n:=51) sieve_607_657 sieve_657_708
private def sieve_708_733_digits : List ℕ := [708,716,722,726]
private theorem sieve_708_733 : (List.range' 708 25).filter live = sieve_708_733_digits := by decide +kernel
private def sieve_733_759_digits : List ℕ := [740,746,756]
private theorem sieve_733_759 : (List.range' 733 26).filter live = sieve_733_759_digits := by decide +kernel
private def sieve_708_759_digits : List ℕ := sieve_708_733_digits++sieve_733_759_digits
private theorem sieve_708_759 : (List.range' 708 51).filter live = sieve_708_759_digits := join_filters (lo:=708) (m:=25) (n:=26) sieve_708_733 sieve_733_759
private def sieve_759_784_digits : List ℕ := [762,768,776,782]
private theorem sieve_759_784 : (List.range' 759 25).filter live = sieve_759_784_digits := by decide +kernel
private def sieve_784_810_digits : List ℕ := [792,798,806]
private theorem sieve_784_810 : (List.range' 784 26).filter live = sieve_784_810_digits := by decide +kernel
private def sieve_759_810_digits : List ℕ := sieve_759_784_digits++sieve_784_810_digits
private theorem sieve_759_810 : (List.range' 759 51).filter live = sieve_759_810_digits := join_filters (lo:=759) (m:=25) (n:=26) sieve_759_784 sieve_784_810
private def sieve_708_810_digits : List ℕ := sieve_708_759_digits++sieve_759_810_digits
private theorem sieve_708_810 : (List.range' 708 102).filter live = sieve_708_810_digits := join_filters (lo:=708) (m:=51) (n:=51) sieve_708_759 sieve_759_810
private def sieve_607_810_digits : List ℕ := sieve_607_708_digits++sieve_708_810_digits
private theorem sieve_607_810 : (List.range' 607 203).filter live = sieve_607_810_digits := join_filters (lo:=607) (m:=101) (n:=102) sieve_607_708 sieve_708_810
private def sieve_405_810_digits : List ℕ := sieve_405_607_digits++sieve_607_810_digits
private theorem sieve_405_810 : (List.range' 405 405).filter live = sieve_405_810_digits := join_filters (lo:=405) (m:=202) (n:=203) sieve_405_607 sieve_607_810
private def sieve_0_810_digits : List ℕ := sieve_0_405_digits++sieve_405_810_digits
private theorem sieve_0_810 : (List.range' 0 810).filter live = sieve_0_810_digits := join_filters (lo:=0) (m:=405) (n:=405) sieve_0_405 sieve_405_810
private def sieve_810_835_digits : List ℕ := [810,812,818,828]
private theorem sieve_810_835 : (List.range' 810 25).filter live = sieve_810_835_digits := by decide +kernel
private def sieve_835_860_digits : List ℕ := [840,846,858]
private theorem sieve_835_860 : (List.range' 835 25).filter live = sieve_835_860_digits := by decide +kernel
private def sieve_810_860_digits : List ℕ := sieve_810_835_digits++sieve_835_860_digits
private theorem sieve_810_860 : (List.range' 810 50).filter live = sieve_810_860_digits := join_filters (lo:=810) (m:=25) (n:=25) sieve_810_835 sieve_835_860
private def sieve_860_885_digits : List ℕ := [860,866,870,872,876,882]
private theorem sieve_860_885 : (List.range' 860 25).filter live = sieve_860_885_digits := by decide +kernel
private def sieve_885_911_digits : List ℕ := [888,890,900]
private theorem sieve_885_911 : (List.range' 885 26).filter live = sieve_885_911_digits := by decide +kernel
private def sieve_860_911_digits : List ℕ := sieve_860_885_digits++sieve_885_911_digits
private theorem sieve_860_911 : (List.range' 860 51).filter live = sieve_860_911_digits := join_filters (lo:=860) (m:=25) (n:=26) sieve_860_885 sieve_885_911
private def sieve_810_911_digits : List ℕ := sieve_810_860_digits++sieve_860_911_digits
private theorem sieve_810_911 : (List.range' 810 101).filter live = sieve_810_911_digits := join_filters (lo:=810) (m:=50) (n:=51) sieve_810_860 sieve_860_911
private def sieve_911_936_digits : List ℕ := [912,926,930]
private theorem sieve_911_936 : (List.range' 911 25).filter live = sieve_911_936_digits := by decide +kernel
private def sieve_936_961_digits : List ℕ := [938,942,950,956,960]
private theorem sieve_936_961 : (List.range' 936 25).filter live = sieve_936_961_digits := by decide +kernel
private def sieve_911_961_digits : List ℕ := sieve_911_936_digits++sieve_936_961_digits
private theorem sieve_911_961 : (List.range' 911 50).filter live = sieve_911_961_digits := join_filters (lo:=911) (m:=25) (n:=25) sieve_911_936 sieve_936_961
private def sieve_961_986_digits : List ℕ := [966,968,980]
private theorem sieve_961_986 : (List.range' 961 25).filter live = sieve_961_986_digits := by decide +kernel
private def sieve_986_1012_digits : List ℕ := [986,992,1002,1008]
private theorem sieve_986_1012 : (List.range' 986 26).filter live = sieve_986_1012_digits := by decide +kernel
private def sieve_961_1012_digits : List ℕ := sieve_961_986_digits++sieve_986_1012_digits
private theorem sieve_961_1012 : (List.range' 961 51).filter live = sieve_961_1012_digits := join_filters (lo:=961) (m:=25) (n:=26) sieve_961_986 sieve_986_1012
private def sieve_911_1012_digits : List ℕ := sieve_911_961_digits++sieve_961_1012_digits
private theorem sieve_911_1012 : (List.range' 911 101).filter live = sieve_911_1012_digits := join_filters (lo:=911) (m:=50) (n:=51) sieve_911_961 sieve_961_1012
private def sieve_810_1012_digits : List ℕ := sieve_810_911_digits++sieve_911_1012_digits
private theorem sieve_810_1012 : (List.range' 810 202).filter live = sieve_810_1012_digits := join_filters (lo:=810) (m:=101) (n:=101) sieve_810_911 sieve_911_1012
private def sieve_1012_1037_digits : List ℕ := [1020,1022,1026]
private theorem sieve_1012_1037 : (List.range' 1012 25).filter live = sieve_1012_1037_digits := by decide +kernel
private def sieve_1037_1062_digits : List ℕ := [1040,1052,1056,1058]
private theorem sieve_1037_1062 : (List.range' 1037 25).filter live = sieve_1037_1062_digits := by decide +kernel
private def sieve_1012_1062_digits : List ℕ := sieve_1012_1037_digits++sieve_1037_1062_digits
private theorem sieve_1012_1062 : (List.range' 1012 50).filter live = sieve_1012_1062_digits := join_filters (lo:=1012) (m:=25) (n:=25) sieve_1012_1037 sieve_1037_1062
private def sieve_1062_1087_digits : List ℕ := [1062,1068,1080,1082,1086]
private theorem sieve_1062_1087 : (List.range' 1062 25).filter live = sieve_1062_1087_digits := by decide +kernel
private def sieve_1087_1113_digits : List ℕ := [1098,1110,1112]
private theorem sieve_1087_1113 : (List.range' 1087 26).filter live = sieve_1087_1113_digits := by decide +kernel
private def sieve_1062_1113_digits : List ℕ := sieve_1062_1087_digits++sieve_1087_1113_digits
private theorem sieve_1062_1113 : (List.range' 1062 51).filter live = sieve_1062_1113_digits := join_filters (lo:=1062) (m:=25) (n:=26) sieve_1062_1087 sieve_1087_1113
private def sieve_1012_1113_digits : List ℕ := sieve_1012_1062_digits++sieve_1062_1113_digits
private theorem sieve_1012_1113 : (List.range' 1012 101).filter live = sieve_1012_1113_digits := join_filters (lo:=1012) (m:=50) (n:=51) sieve_1012_1062 sieve_1062_1113
private def sieve_1113_1138_digits : List ℕ := [1118,1122]
private theorem sieve_1113_1138 : (List.range' 1113 25).filter live = sieve_1113_1138_digits := by decide +kernel
private def sieve_1138_1164_digits : List ℕ := [1142,1146,1148]
private theorem sieve_1138_1164 : (List.range' 1138 26).filter live = sieve_1138_1164_digits := by decide +kernel
private def sieve_1113_1164_digits : List ℕ := sieve_1113_1138_digits++sieve_1138_1164_digits
private theorem sieve_1113_1164 : (List.range' 1113 51).filter live = sieve_1113_1164_digits := join_filters (lo:=1113) (m:=25) (n:=26) sieve_1113_1138 sieve_1138_1164
private def sieve_1164_1189_digits : List ℕ := [1166,1170,1176,1178,1188]
private theorem sieve_1164_1189 : (List.range' 1164 25).filter live = sieve_1164_1189_digits := by decide +kernel
private def sieve_1189_1215_digits : List ℕ := [1190,1196,1202,1212]
private theorem sieve_1189_1215 : (List.range' 1189 26).filter live = sieve_1189_1215_digits := by decide +kernel
private def sieve_1164_1215_digits : List ℕ := sieve_1164_1189_digits++sieve_1189_1215_digits
private theorem sieve_1164_1215 : (List.range' 1164 51).filter live = sieve_1164_1215_digits := join_filters (lo:=1164) (m:=25) (n:=26) sieve_1164_1189 sieve_1189_1215
private def sieve_1113_1215_digits : List ℕ := sieve_1113_1164_digits++sieve_1164_1215_digits
private theorem sieve_1113_1215 : (List.range' 1113 102).filter live = sieve_1113_1215_digits := join_filters (lo:=1113) (m:=51) (n:=51) sieve_1113_1164 sieve_1164_1215
private def sieve_1012_1215_digits : List ℕ := sieve_1012_1113_digits++sieve_1113_1215_digits
private theorem sieve_1012_1215 : (List.range' 1012 203).filter live = sieve_1012_1215_digits := join_filters (lo:=1012) (m:=101) (n:=102) sieve_1012_1113 sieve_1113_1215
private def sieve_810_1215_digits : List ℕ := sieve_810_1012_digits++sieve_1012_1215_digits
private theorem sieve_810_1215 : (List.range' 810 405).filter live = sieve_810_1215_digits := join_filters (lo:=810) (m:=202) (n:=203) sieve_810_1012 sieve_1012_1215
private def sieve_1215_1240_digits : List ℕ := [1220,1236,1238]
private theorem sieve_1215_1240 : (List.range' 1215 25).filter live = sieve_1215_1240_digits := by decide +kernel
private def sieve_1240_1265_digits : List ℕ := [1250,1260,1262]
private theorem sieve_1240_1265 : (List.range' 1240 25).filter live = sieve_1240_1265_digits := by decide +kernel
private def sieve_1215_1265_digits : List ℕ := sieve_1215_1240_digits++sieve_1240_1265_digits
private theorem sieve_1215_1265 : (List.range' 1215 50).filter live = sieve_1215_1265_digits := join_filters (lo:=1215) (m:=25) (n:=25) sieve_1215_1240 sieve_1240_1265
private def sieve_1265_1290_digits : List ℕ := [1266,1272,1278]
private theorem sieve_1265_1290 : (List.range' 1265 25).filter live = sieve_1265_1290_digits := by decide +kernel
private def sieve_1290_1316_digits : List ℕ := [1290,1296,1302,1308]
private theorem sieve_1290_1316 : (List.range' 1290 26).filter live = sieve_1290_1316_digits := by decide +kernel
private def sieve_1265_1316_digits : List ℕ := sieve_1265_1290_digits++sieve_1290_1316_digits
private theorem sieve_1265_1316 : (List.range' 1265 51).filter live = sieve_1265_1316_digits := join_filters (lo:=1265) (m:=25) (n:=26) sieve_1265_1290 sieve_1290_1316
private def sieve_1215_1316_digits : List ℕ := sieve_1215_1265_digits++sieve_1265_1316_digits
private theorem sieve_1215_1316 : (List.range' 1215 101).filter live = sieve_1215_1316_digits := join_filters (lo:=1215) (m:=50) (n:=51) sieve_1215_1265 sieve_1265_1316
private def sieve_1316_1341_digits : List ℕ := [1328,1332]
private theorem sieve_1316_1341 : (List.range' 1316 25).filter live = sieve_1316_1341_digits := by decide +kernel
private def sieve_1341_1367_digits : List ℕ := [1346,1350,1352,1356]
private theorem sieve_1341_1367 : (List.range' 1341 26).filter live = sieve_1341_1367_digits := by decide +kernel
private def sieve_1316_1367_digits : List ℕ := sieve_1316_1341_digits++sieve_1341_1367_digits
private theorem sieve_1316_1367 : (List.range' 1316 51).filter live = sieve_1316_1367_digits := join_filters (lo:=1316) (m:=25) (n:=26) sieve_1316_1341 sieve_1341_1367
private def sieve_1367_1392_digits : List ℕ := [1370,1376]
private theorem sieve_1367_1392 : (List.range' 1367 25).filter live = sieve_1367_1392_digits := by decide +kernel
private def sieve_1392_1418_digits : List ℕ := [1392,1400,1406,1416]
private theorem sieve_1392_1418 : (List.range' 1392 26).filter live = sieve_1392_1418_digits := by decide +kernel
private def sieve_1367_1418_digits : List ℕ := sieve_1367_1392_digits++sieve_1392_1418_digits
private theorem sieve_1367_1418 : (List.range' 1367 51).filter live = sieve_1367_1418_digits := join_filters (lo:=1367) (m:=25) (n:=26) sieve_1367_1392 sieve_1392_1418
private def sieve_1316_1418_digits : List ℕ := sieve_1316_1367_digits++sieve_1367_1418_digits
private theorem sieve_1316_1418 : (List.range' 1316 102).filter live = sieve_1316_1418_digits := join_filters (lo:=1316) (m:=51) (n:=51) sieve_1316_1367 sieve_1367_1418
private def sieve_1215_1418_digits : List ℕ := sieve_1215_1316_digits++sieve_1316_1418_digits
private theorem sieve_1215_1418 : (List.range' 1215 203).filter live = sieve_1215_1418_digits := join_filters (lo:=1215) (m:=101) (n:=102) sieve_1215_1316 sieve_1316_1418
private def sieve_1418_1443_digits : List ℕ := [1418,1428,1430,1436]
private theorem sieve_1418_1443 : (List.range' 1418 25).filter live = sieve_1418_1443_digits := by decide +kernel
private def sieve_1443_1468_digits : List ℕ := [1448,1458]
private theorem sieve_1443_1468 : (List.range' 1443 25).filter live = sieve_1443_1468_digits := by decide +kernel
private def sieve_1418_1468_digits : List ℕ := sieve_1418_1443_digits++sieve_1443_1468_digits
private theorem sieve_1418_1468 : (List.range' 1418 50).filter live = sieve_1418_1468_digits := join_filters (lo:=1418) (m:=25) (n:=25) sieve_1418_1443 sieve_1443_1468
private def sieve_1468_1493_digits : List ℕ := [1470,1476,1478,1488]
private theorem sieve_1468_1493 : (List.range' 1468 25).filter live = sieve_1468_1493_digits := by decide +kernel
private def sieve_1493_1519_digits : List ℕ := [1496,1500,1502]
private theorem sieve_1493_1519 : (List.range' 1493 26).filter live = sieve_1493_1519_digits := by decide +kernel
private def sieve_1468_1519_digits : List ℕ := sieve_1468_1493_digits++sieve_1493_1519_digits
private theorem sieve_1468_1519 : (List.range' 1468 51).filter live = sieve_1468_1519_digits := join_filters (lo:=1468) (m:=25) (n:=26) sieve_1468_1493 sieve_1493_1519
private def sieve_1418_1519_digits : List ℕ := sieve_1418_1468_digits++sieve_1468_1519_digits
private theorem sieve_1418_1519 : (List.range' 1418 101).filter live = sieve_1418_1519_digits := join_filters (lo:=1418) (m:=50) (n:=51) sieve_1418_1468 sieve_1468_1519
private def sieve_1519_1544_digits : List ℕ := [1520,1530,1532,1538,1542]
private theorem sieve_1519_1544 : (List.range' 1519 25).filter live = sieve_1519_1544_digits := by decide +kernel
private def sieve_1544_1570_digits : List ℕ := [1560,1566,1568]
private theorem sieve_1544_1570 : (List.range' 1544 26).filter live = sieve_1544_1570_digits := by decide +kernel
private def sieve_1519_1570_digits : List ℕ := sieve_1519_1544_digits++sieve_1544_1570_digits
private theorem sieve_1519_1570 : (List.range' 1519 51).filter live = sieve_1519_1570_digits := join_filters (lo:=1519) (m:=25) (n:=26) sieve_1519_1544 sieve_1544_1570
private def sieve_1570_1595_digits : List ℕ := [1590]
private theorem sieve_1570_1595 : (List.range' 1570 25).filter live = sieve_1570_1595_digits := by decide +kernel
private def sieve_1595_1621_digits : List ℕ := [1602,1608,1610]
private theorem sieve_1595_1621 : (List.range' 1595 26).filter live = sieve_1595_1621_digits := by decide +kernel
private def sieve_1570_1621_digits : List ℕ := sieve_1570_1595_digits++sieve_1595_1621_digits
private theorem sieve_1570_1621 : (List.range' 1570 51).filter live = sieve_1570_1621_digits := join_filters (lo:=1570) (m:=25) (n:=26) sieve_1570_1595 sieve_1595_1621
private def sieve_1519_1621_digits : List ℕ := sieve_1519_1570_digits++sieve_1570_1621_digits
private theorem sieve_1519_1621 : (List.range' 1519 102).filter live = sieve_1519_1621_digits := join_filters (lo:=1519) (m:=51) (n:=51) sieve_1519_1570 sieve_1570_1621
private def sieve_1418_1621_digits : List ℕ := sieve_1418_1519_digits++sieve_1519_1621_digits
private theorem sieve_1418_1621 : (List.range' 1418 203).filter live = sieve_1418_1621_digits := join_filters (lo:=1418) (m:=101) (n:=102) sieve_1418_1519 sieve_1519_1621
private def sieve_1215_1621_digits : List ℕ := sieve_1215_1418_digits++sieve_1418_1621_digits
private theorem sieve_1215_1621 : (List.range' 1215 406).filter live = sieve_1215_1621_digits := join_filters (lo:=1215) (m:=203) (n:=203) sieve_1215_1418 sieve_1418_1621
private def sieve_810_1621_digits : List ℕ := sieve_810_1215_digits++sieve_1215_1621_digits
private theorem sieve_810_1621 : (List.range' 810 811).filter live = sieve_810_1621_digits := join_filters (lo:=810) (m:=405) (n:=406) sieve_810_1215 sieve_1215_1621
private def sieve_0_1621_digits : List ℕ := sieve_0_810_digits++sieve_810_1621_digits
private theorem sieve_0_1621 : (List.range' 0 1621).filter live = sieve_0_1621_digits := join_filters (lo:=0) (m:=810) (n:=811) sieve_0_810 sieve_810_1621
private def sieve_1621_1646_digits : List ℕ := [1626,1632,1638,1640]
private theorem sieve_1621_1646 : (List.range' 1621 25).filter live = sieve_1621_1646_digits := by decide +kernel
private def sieve_1646_1671_digits : List ℕ := [1646,1652,1656,1670]
private theorem sieve_1646_1671 : (List.range' 1646 25).filter live = sieve_1646_1671_digits := by decide +kernel
private def sieve_1621_1671_digits : List ℕ := sieve_1621_1646_digits++sieve_1646_1671_digits
private theorem sieve_1621_1671 : (List.range' 1621 50).filter live = sieve_1621_1671_digits := join_filters (lo:=1621) (m:=25) (n:=25) sieve_1621_1646 sieve_1646_1671
private def sieve_1671_1696_digits : List ℕ := [1680,1682,1692]
private theorem sieve_1671_1696 : (List.range' 1671 25).filter live = sieve_1671_1696_digits := by decide +kernel
private def sieve_1696_1722_digits : List ℕ := [1706,1712,1716]
private theorem sieve_1696_1722 : (List.range' 1696 26).filter live = sieve_1696_1722_digits := by decide +kernel
private def sieve_1671_1722_digits : List ℕ := sieve_1671_1696_digits++sieve_1696_1722_digits
private theorem sieve_1671_1722 : (List.range' 1671 51).filter live = sieve_1671_1722_digits := join_filters (lo:=1671) (m:=25) (n:=26) sieve_1671_1696 sieve_1696_1722
private def sieve_1621_1722_digits : List ℕ := sieve_1621_1671_digits++sieve_1671_1722_digits
private theorem sieve_1621_1722 : (List.range' 1621 101).filter live = sieve_1621_1722_digits := join_filters (lo:=1621) (m:=50) (n:=51) sieve_1621_1671 sieve_1671_1722
private def sieve_1722_1747_digits : List ℕ := [1722,1728,1730]
private theorem sieve_1722_1747 : (List.range' 1722 25).filter live = sieve_1722_1747_digits := by decide +kernel
private def sieve_1747_1772_digits : List ℕ := [1748,1758,1766,1770]
private theorem sieve_1747_1772 : (List.range' 1747 25).filter live = sieve_1747_1772_digits := by decide +kernel
private def sieve_1722_1772_digits : List ℕ := sieve_1722_1747_digits++sieve_1747_1772_digits
private theorem sieve_1722_1772 : (List.range' 1722 50).filter live = sieve_1722_1772_digits := join_filters (lo:=1722) (m:=25) (n:=25) sieve_1722_1747 sieve_1747_1772
private def sieve_1772_1797_digits : List ℕ := [1772,1790,1796]
private theorem sieve_1772_1797 : (List.range' 1772 25).filter live = sieve_1772_1797_digits := by decide +kernel
private def sieve_1797_1823_digits : List ℕ := [1800,1806,1812,1818]
private theorem sieve_1797_1823 : (List.range' 1797 26).filter live = sieve_1797_1823_digits := by decide +kernel
private def sieve_1772_1823_digits : List ℕ := sieve_1772_1797_digits++sieve_1797_1823_digits
private theorem sieve_1772_1823 : (List.range' 1772 51).filter live = sieve_1772_1823_digits := join_filters (lo:=1772) (m:=25) (n:=26) sieve_1772_1797 sieve_1797_1823
private def sieve_1722_1823_digits : List ℕ := sieve_1722_1772_digits++sieve_1772_1823_digits
private theorem sieve_1722_1823 : (List.range' 1722 101).filter live = sieve_1722_1823_digits := join_filters (lo:=1722) (m:=50) (n:=51) sieve_1722_1772 sieve_1772_1823
private def sieve_1621_1823_digits : List ℕ := sieve_1621_1722_digits++sieve_1722_1823_digits
private theorem sieve_1621_1823 : (List.range' 1621 202).filter live = sieve_1621_1823_digits := join_filters (lo:=1621) (m:=101) (n:=101) sieve_1621_1722 sieve_1722_1823
private def sieve_1823_1848_digits : List ℕ := [1826,1832,1836,1838]
private theorem sieve_1823_1848 : (List.range' 1823 25).filter live = sieve_1823_1848_digits := by decide +kernel
private def sieve_1848_1873_digits : List ℕ := [1848,1850,1862,1866,1868]
private theorem sieve_1848_1873 : (List.range' 1848 25).filter live = sieve_1848_1873_digits := by decide +kernel
private def sieve_1823_1873_digits : List ℕ := sieve_1823_1848_digits++sieve_1848_1873_digits
private theorem sieve_1823_1873 : (List.range' 1823 50).filter live = sieve_1823_1873_digits := join_filters (lo:=1823) (m:=25) (n:=25) sieve_1823_1848 sieve_1848_1873
private def sieve_1873_1898_digits : List ℕ := [1878,1880,1892,1896]
private theorem sieve_1873_1898 : (List.range' 1873 25).filter live = sieve_1873_1898_digits := by decide +kernel
private def sieve_1898_1924_digits : List ℕ := [1898,1902,1910,1916]
private theorem sieve_1898_1924 : (List.range' 1898 26).filter live = sieve_1898_1924_digits := by decide +kernel
private def sieve_1873_1924_digits : List ℕ := sieve_1873_1898_digits++sieve_1898_1924_digits
private theorem sieve_1873_1924 : (List.range' 1873 51).filter live = sieve_1873_1924_digits := join_filters (lo:=1873) (m:=25) (n:=26) sieve_1873_1898 sieve_1898_1924
private def sieve_1823_1924_digits : List ℕ := sieve_1823_1873_digits++sieve_1873_1924_digits
private theorem sieve_1823_1924 : (List.range' 1823 101).filter live = sieve_1823_1924_digits := join_filters (lo:=1823) (m:=50) (n:=51) sieve_1823_1873 sieve_1873_1924
private def sieve_1924_1949_digits : List ℕ := [1926,1932,1938,1940,1946]
private theorem sieve_1924_1949 : (List.range' 1924 25).filter live = sieve_1924_1949_digits := by decide +kernel
private def sieve_1949_1975_digits : List ℕ := [1962]
private theorem sieve_1949_1975 : (List.range' 1949 26).filter live = sieve_1949_1975_digits := by decide +kernel
private def sieve_1924_1975_digits : List ℕ := sieve_1924_1949_digits++sieve_1949_1975_digits
private theorem sieve_1924_1975 : (List.range' 1924 51).filter live = sieve_1924_1975_digits := join_filters (lo:=1924) (m:=25) (n:=26) sieve_1924_1949 sieve_1949_1975
private def sieve_1975_2000_digits : List ℕ := [1980,1982,1988,1992]
private theorem sieve_1975_2000 : (List.range' 1975 25).filter live = sieve_1975_2000_digits := by decide +kernel
private def sieve_2000_2026_digits : List ℕ := [2000,2006,2016,2022]
private theorem sieve_2000_2026 : (List.range' 2000 26).filter live = sieve_2000_2026_digits := by decide +kernel
private def sieve_1975_2026_digits : List ℕ := sieve_1975_2000_digits++sieve_2000_2026_digits
private theorem sieve_1975_2026 : (List.range' 1975 51).filter live = sieve_1975_2026_digits := join_filters (lo:=1975) (m:=25) (n:=26) sieve_1975_2000 sieve_2000_2026
private def sieve_1924_2026_digits : List ℕ := sieve_1924_1975_digits++sieve_1975_2026_digits
private theorem sieve_1924_2026 : (List.range' 1924 102).filter live = sieve_1924_2026_digits := join_filters (lo:=1924) (m:=51) (n:=51) sieve_1924_1975 sieve_1975_2026
private def sieve_1823_2026_digits : List ℕ := sieve_1823_1924_digits++sieve_1924_2026_digits
private theorem sieve_1823_2026 : (List.range' 1823 203).filter live = sieve_1823_2026_digits := join_filters (lo:=1823) (m:=101) (n:=102) sieve_1823_1924 sieve_1924_2026
private def sieve_1621_2026_digits : List ℕ := sieve_1621_1823_digits++sieve_1823_2026_digits
private theorem sieve_1621_2026 : (List.range' 1621 405).filter live = sieve_1621_2026_digits := join_filters (lo:=1621) (m:=202) (n:=203) sieve_1621_1823 sieve_1823_2026
private def sieve_2026_2051_digits : List ℕ := [2028,2036,2046,2048]
private theorem sieve_2026_2051 : (List.range' 2026 25).filter live = sieve_2026_2051_digits := by decide +kernel
private def sieve_2051_2076_digits : List ℕ := [2060,2066,2070,2072]
private theorem sieve_2051_2076 : (List.range' 2051 25).filter live = sieve_2051_2076_digits := by decide +kernel
private def sieve_2026_2076_digits : List ℕ := sieve_2026_2051_digits++sieve_2051_2076_digits
private theorem sieve_2026_2076 : (List.range' 2026 50).filter live = sieve_2026_2076_digits := join_filters (lo:=2026) (m:=25) (n:=25) sieve_2026_2051 sieve_2051_2076
private def sieve_2076_2101_digits : List ℕ := [2076,2078,2088,2100]
private theorem sieve_2076_2101 : (List.range' 2076 25).filter live = sieve_2076_2101_digits := by decide +kernel
private def sieve_2101_2127_digits : List ℕ := [2102,2108,2112,2120]
private theorem sieve_2101_2127 : (List.range' 2101 26).filter live = sieve_2101_2127_digits := by decide +kernel
private def sieve_2076_2127_digits : List ℕ := sieve_2076_2101_digits++sieve_2101_2127_digits
private theorem sieve_2076_2127 : (List.range' 2076 51).filter live = sieve_2076_2127_digits := join_filters (lo:=2076) (m:=25) (n:=26) sieve_2076_2101 sieve_2101_2127
private def sieve_2026_2127_digits : List ℕ := sieve_2026_2076_digits++sieve_2076_2127_digits
private theorem sieve_2026_2127 : (List.range' 2026 101).filter live = sieve_2026_2127_digits := join_filters (lo:=2026) (m:=50) (n:=51) sieve_2026_2076 sieve_2076_2127
private def sieve_2127_2152_digits : List ℕ := [2130,2132,2148]
private theorem sieve_2127_2152 : (List.range' 2127 25).filter live = sieve_2127_2152_digits := by decide +kernel
private def sieve_2152_2178_digits : List ℕ := []
private theorem sieve_2152_2178 : (List.range' 2152 26).filter live = sieve_2152_2178_digits := by decide +kernel
private def sieve_2127_2178_digits : List ℕ := sieve_2127_2152_digits++sieve_2152_2178_digits
private theorem sieve_2127_2178 : (List.range' 2127 51).filter live = sieve_2127_2178_digits := join_filters (lo:=2127) (m:=25) (n:=26) sieve_2127_2152 sieve_2152_2178
private def sieve_2178_2203_digits : List ℕ := [2178,2186,2190,2192,2198,2202]
private theorem sieve_2178_2203 : (List.range' 2178 25).filter live = sieve_2178_2203_digits := by decide +kernel
private def sieve_2203_2229_digits : List ℕ := [2210,2226]
private theorem sieve_2203_2229 : (List.range' 2203 26).filter live = sieve_2203_2229_digits := by decide +kernel
private def sieve_2178_2229_digits : List ℕ := sieve_2178_2203_digits++sieve_2203_2229_digits
private theorem sieve_2178_2229 : (List.range' 2178 51).filter live = sieve_2178_2229_digits := join_filters (lo:=2178) (m:=25) (n:=26) sieve_2178_2203 sieve_2203_2229
private def sieve_2127_2229_digits : List ℕ := sieve_2127_2178_digits++sieve_2178_2229_digits
private theorem sieve_2127_2229 : (List.range' 2127 102).filter live = sieve_2127_2229_digits := join_filters (lo:=2127) (m:=51) (n:=51) sieve_2127_2178 sieve_2178_2229
private def sieve_2026_2229_digits : List ℕ := sieve_2026_2127_digits++sieve_2127_2229_digits
private theorem sieve_2026_2229 : (List.range' 2026 203).filter live = sieve_2026_2229_digits := join_filters (lo:=2026) (m:=101) (n:=102) sieve_2026_2127 sieve_2127_2229
private def sieve_2229_2254_digits : List ℕ := [2240,2252]
private theorem sieve_2229_2254 : (List.range' 2229 25).filter live = sieve_2229_2254_digits := by decide +kernel
private def sieve_2254_2279_digits : List ℕ := [2256,2258,2268]
private theorem sieve_2254_2279 : (List.range' 2254 25).filter live = sieve_2254_2279_digits := by decide +kernel
private def sieve_2229_2279_digits : List ℕ := sieve_2229_2254_digits++sieve_2254_2279_digits
private theorem sieve_2229_2279 : (List.range' 2229 50).filter live = sieve_2229_2279_digits := join_filters (lo:=2229) (m:=25) (n:=25) sieve_2229_2254 sieve_2254_2279
private def sieve_2279_2304_digits : List ℕ := [2280,2286]
private theorem sieve_2279_2304 : (List.range' 2279 25).filter live = sieve_2279_2304_digits := by decide +kernel
private def sieve_2304_2330_digits : List ℕ := [2310,2312,2316,2318]
private theorem sieve_2304_2330 : (List.range' 2304 26).filter live = sieve_2304_2330_digits := by decide +kernel
private def sieve_2279_2330_digits : List ℕ := sieve_2279_2304_digits++sieve_2304_2330_digits
private theorem sieve_2279_2330 : (List.range' 2279 51).filter live = sieve_2279_2330_digits := join_filters (lo:=2279) (m:=25) (n:=26) sieve_2279_2304 sieve_2304_2330
private def sieve_2229_2330_digits : List ℕ := sieve_2229_2279_digits++sieve_2279_2330_digits
private theorem sieve_2229_2330 : (List.range' 2229 101).filter live = sieve_2229_2330_digits := join_filters (lo:=2229) (m:=50) (n:=51) sieve_2229_2279 sieve_2279_2330
private def sieve_2330_2355_digits : List ℕ := [2336,2342,2352]
private theorem sieve_2330_2355 : (List.range' 2330 25).filter live = sieve_2330_2355_digits := by decide +kernel
private def sieve_2355_2381_digits : List ℕ := [2358,2360,2366,2372]
private theorem sieve_2355_2381 : (List.range' 2355 26).filter live = sieve_2355_2381_digits := by decide +kernel
private def sieve_2330_2381_digits : List ℕ := sieve_2330_2355_digits++sieve_2355_2381_digits
private theorem sieve_2330_2381 : (List.range' 2330 51).filter live = sieve_2330_2381_digits := join_filters (lo:=2330) (m:=25) (n:=26) sieve_2330_2355 sieve_2355_2381
private def sieve_2381_2406_digits : List ℕ := [2388,2396,2400]
private theorem sieve_2381_2406 : (List.range' 2381 25).filter live = sieve_2381_2406_digits := by decide +kernel
private def sieve_2406_2432_digits : List ℕ := [2406,2408,2412,2430]
private theorem sieve_2406_2432 : (List.range' 2406 26).filter live = sieve_2406_2432_digits := by decide +kernel
private def sieve_2381_2432_digits : List ℕ := sieve_2381_2406_digits++sieve_2406_2432_digits
private theorem sieve_2381_2432 : (List.range' 2381 51).filter live = sieve_2381_2432_digits := join_filters (lo:=2381) (m:=25) (n:=26) sieve_2381_2406 sieve_2406_2432
private def sieve_2330_2432_digits : List ℕ := sieve_2330_2381_digits++sieve_2381_2432_digits
private theorem sieve_2330_2432 : (List.range' 2330 102).filter live = sieve_2330_2432_digits := join_filters (lo:=2330) (m:=51) (n:=51) sieve_2330_2381 sieve_2381_2432
private def sieve_2229_2432_digits : List ℕ := sieve_2229_2330_digits++sieve_2330_2432_digits
private theorem sieve_2229_2432 : (List.range' 2229 203).filter live = sieve_2229_2432_digits := join_filters (lo:=2229) (m:=101) (n:=102) sieve_2229_2330 sieve_2330_2432
private def sieve_2026_2432_digits : List ℕ := sieve_2026_2229_digits++sieve_2229_2432_digits
private theorem sieve_2026_2432 : (List.range' 2026 406).filter live = sieve_2026_2432_digits := join_filters (lo:=2026) (m:=203) (n:=203) sieve_2026_2229 sieve_2229_2432
private def sieve_1621_2432_digits : List ℕ := sieve_1621_2026_digits++sieve_2026_2432_digits
private theorem sieve_1621_2432 : (List.range' 1621 811).filter live = sieve_1621_2432_digits := join_filters (lo:=1621) (m:=405) (n:=406) sieve_1621_2026 sieve_2026_2432
private def sieve_2432_2457_digits : List ℕ := [2438,2442,2450,2456]
private theorem sieve_2432_2457 : (List.range' 2432 25).filter live = sieve_2432_2457_digits := by decide +kernel
private def sieve_2457_2482_digits : List ℕ := [2462,2468,2478]
private theorem sieve_2457_2482 : (List.range' 2457 25).filter live = sieve_2457_2482_digits := by decide +kernel
private def sieve_2432_2482_digits : List ℕ := sieve_2432_2457_digits++sieve_2457_2482_digits
private theorem sieve_2432_2482 : (List.range' 2432 50).filter live = sieve_2432_2482_digits := join_filters (lo:=2432) (m:=25) (n:=25) sieve_2432_2457 sieve_2457_2482
private def sieve_2482_2507_digits : List ℕ := [2486,2490,2492,2496]
private theorem sieve_2482_2507 : (List.range' 2482 25).filter live = sieve_2482_2507_digits := by decide +kernel
private def sieve_2507_2533_digits : List ℕ := [2508,2510,2522,2528]
private theorem sieve_2507_2533 : (List.range' 2507 26).filter live = sieve_2507_2533_digits := by decide +kernel
private def sieve_2482_2533_digits : List ℕ := sieve_2482_2507_digits++sieve_2507_2533_digits
private theorem sieve_2482_2533 : (List.range' 2482 51).filter live = sieve_2482_2533_digits := join_filters (lo:=2482) (m:=25) (n:=26) sieve_2482_2507 sieve_2507_2533
private def sieve_2432_2533_digits : List ℕ := sieve_2432_2482_digits++sieve_2482_2533_digits
private theorem sieve_2432_2533 : (List.range' 2432 101).filter live = sieve_2432_2533_digits := join_filters (lo:=2432) (m:=50) (n:=51) sieve_2432_2482 sieve_2482_2533
private def sieve_2533_2558_digits : List ℕ := [2538,2552]
private theorem sieve_2533_2558 : (List.range' 2533 25).filter live = sieve_2533_2558_digits := by decide +kernel
private def sieve_2558_2583_digits : List ℕ := [2562,2570,2576,2580,2582]
private theorem sieve_2558_2583 : (List.range' 2558 25).filter live = sieve_2558_2583_digits := by decide +kernel
private def sieve_2533_2583_digits : List ℕ := sieve_2533_2558_digits++sieve_2558_2583_digits
private theorem sieve_2533_2583 : (List.range' 2533 50).filter live = sieve_2533_2583_digits := join_filters (lo:=2533) (m:=25) (n:=25) sieve_2533_2558 sieve_2558_2583
private def sieve_2583_2608_digits : List ℕ := [2592,2598,2606]
private theorem sieve_2583_2608 : (List.range' 2583 25).filter live = sieve_2583_2608_digits := by decide +kernel
private def sieve_2608_2634_digits : List ℕ := [2616,2618,2622,2630]
private theorem sieve_2608_2634 : (List.range' 2608 26).filter live = sieve_2608_2634_digits := by decide +kernel
private def sieve_2583_2634_digits : List ℕ := sieve_2583_2608_digits++sieve_2608_2634_digits
private theorem sieve_2583_2634 : (List.range' 2583 51).filter live = sieve_2583_2634_digits := join_filters (lo:=2583) (m:=25) (n:=26) sieve_2583_2608 sieve_2608_2634
private def sieve_2533_2634_digits : List ℕ := sieve_2533_2583_digits++sieve_2583_2634_digits
private theorem sieve_2533_2634 : (List.range' 2533 101).filter live = sieve_2533_2634_digits := join_filters (lo:=2533) (m:=50) (n:=51) sieve_2533_2583 sieve_2583_2634
private def sieve_2432_2634_digits : List ℕ := sieve_2432_2533_digits++sieve_2533_2634_digits
private theorem sieve_2432_2634 : (List.range' 2432 202).filter live = sieve_2432_2634_digits := join_filters (lo:=2432) (m:=101) (n:=101) sieve_2432_2533 sieve_2533_2634
private def sieve_2634_2659_digits : List ℕ := [2640,2648,2652,2658]
private theorem sieve_2634_2659 : (List.range' 2634 25).filter live = sieve_2634_2659_digits := by decide +kernel
private def sieve_2659_2684_digits : List ℕ := [2660,2666,2676,2682]
private theorem sieve_2659_2684 : (List.range' 2659 25).filter live = sieve_2659_2684_digits := by decide +kernel
private def sieve_2634_2684_digits : List ℕ := sieve_2634_2659_digits++sieve_2659_2684_digits
private theorem sieve_2634_2684 : (List.range' 2634 50).filter live = sieve_2634_2684_digits := join_filters (lo:=2634) (m:=25) (n:=25) sieve_2634_2659 sieve_2659_2684
private def sieve_2684_2709_digits : List ℕ := [2690,2696,2706,2708]
private theorem sieve_2684_2709 : (List.range' 2684 25).filter live = sieve_2684_2709_digits := by decide +kernel
private def sieve_2709_2735_digits : List ℕ := [2718,2720,2732]
private theorem sieve_2709_2735 : (List.range' 2709 26).filter live = sieve_2709_2735_digits := by decide +kernel
private def sieve_2684_2735_digits : List ℕ := sieve_2684_2709_digits++sieve_2709_2735_digits
private theorem sieve_2684_2735 : (List.range' 2684 51).filter live = sieve_2684_2735_digits := join_filters (lo:=2684) (m:=25) (n:=26) sieve_2684_2709 sieve_2709_2735
private def sieve_2634_2735_digits : List ℕ := sieve_2634_2684_digits++sieve_2684_2735_digits
private theorem sieve_2634_2735 : (List.range' 2634 101).filter live = sieve_2634_2735_digits := join_filters (lo:=2634) (m:=50) (n:=51) sieve_2634_2684 sieve_2684_2735
private def sieve_2735_2760_digits : List ℕ := [2736,2742,2750,2756]
private theorem sieve_2735_2760 : (List.range' 2735 25).filter live = sieve_2735_2760_digits := by decide +kernel
private def sieve_2760_2786_digits : List ℕ := [2760,2762,2778]
private theorem sieve_2760_2786 : (List.range' 2760 26).filter live = sieve_2760_2786_digits := by decide +kernel
private def sieve_2735_2786_digits : List ℕ := sieve_2735_2760_digits++sieve_2760_2786_digits
private theorem sieve_2735_2786 : (List.range' 2735 51).filter live = sieve_2735_2786_digits := join_filters (lo:=2735) (m:=25) (n:=26) sieve_2735_2760 sieve_2760_2786
private def sieve_2786_2811_digits : List ℕ := [2786,2790,2798,2808]
private theorem sieve_2786_2811 : (List.range' 2786 25).filter live = sieve_2786_2811_digits := by decide +kernel
private def sieve_2811_2837_digits : List ℕ := [2820,2822,2826,2828]
private theorem sieve_2811_2837 : (List.range' 2811 26).filter live = sieve_2811_2837_digits := by decide +kernel
private def sieve_2786_2837_digits : List ℕ := sieve_2786_2811_digits++sieve_2811_2837_digits
private theorem sieve_2786_2837 : (List.range' 2786 51).filter live = sieve_2786_2837_digits := join_filters (lo:=2786) (m:=25) (n:=26) sieve_2786_2811 sieve_2811_2837
private def sieve_2735_2837_digits : List ℕ := sieve_2735_2786_digits++sieve_2786_2837_digits
private theorem sieve_2735_2837 : (List.range' 2735 102).filter live = sieve_2735_2837_digits := join_filters (lo:=2735) (m:=51) (n:=51) sieve_2735_2786 sieve_2786_2837
private def sieve_2634_2837_digits : List ℕ := sieve_2634_2735_digits++sieve_2735_2837_digits
private theorem sieve_2634_2837 : (List.range' 2634 203).filter live = sieve_2634_2837_digits := join_filters (lo:=2634) (m:=101) (n:=102) sieve_2634_2735 sieve_2735_2837
private def sieve_2432_2837_digits : List ℕ := sieve_2432_2634_digits++sieve_2634_2837_digits
private theorem sieve_2432_2837 : (List.range' 2432 405).filter live = sieve_2432_2837_digits := join_filters (lo:=2432) (m:=202) (n:=203) sieve_2432_2634 sieve_2634_2837
private def sieve_2837_2862_digits : List ℕ := [2850,2856,2858]
private theorem sieve_2837_2862 : (List.range' 2837 25).filter live = sieve_2837_2862_digits := by decide +kernel
private def sieve_2862_2887_digits : List ℕ := [2862,2868,2882]
private theorem sieve_2862_2887 : (List.range' 2862 25).filter live = sieve_2862_2887_digits := by decide +kernel
private def sieve_2837_2887_digits : List ℕ := sieve_2837_2862_digits++sieve_2862_2887_digits
private theorem sieve_2837_2887 : (List.range' 2837 50).filter live = sieve_2837_2887_digits := join_filters (lo:=2837) (m:=25) (n:=25) sieve_2837_2862 sieve_2862_2887
private def sieve_2887_2912_digits : List ℕ := [2888,2892,2900,2910]
private theorem sieve_2887_2912 : (List.range' 2887 25).filter live = sieve_2887_2912_digits := by decide +kernel
private def sieve_2912_2938_digits : List ℕ := [2912,2918,2928,2930]
private theorem sieve_2912_2938 : (List.range' 2912 26).filter live = sieve_2912_2938_digits := by decide +kernel
private def sieve_2887_2938_digits : List ℕ := sieve_2887_2912_digits++sieve_2912_2938_digits
private theorem sieve_2887_2938 : (List.range' 2887 51).filter live = sieve_2887_2938_digits := join_filters (lo:=2887) (m:=25) (n:=26) sieve_2887_2912 sieve_2912_2938
private def sieve_2837_2938_digits : List ℕ := sieve_2837_2887_digits++sieve_2887_2938_digits
private theorem sieve_2837_2938 : (List.range' 2837 101).filter live = sieve_2837_2938_digits := join_filters (lo:=2837) (m:=50) (n:=51) sieve_2837_2887 sieve_2887_2938
private def sieve_2938_2963_digits : List ℕ := [2940,2952,2958]
private theorem sieve_2938_2963 : (List.range' 2938 25).filter live = sieve_2938_2963_digits := by decide +kernel
private def sieve_2963_2989_digits : List ℕ := [2966,2970,2972,2982]
private theorem sieve_2963_2989 : (List.range' 2963 26).filter live = sieve_2963_2989_digits := by decide +kernel
private def sieve_2938_2989_digits : List ℕ := sieve_2938_2963_digits++sieve_2963_2989_digits
private theorem sieve_2938_2989 : (List.range' 2938 51).filter live = sieve_2938_2989_digits := join_filters (lo:=2938) (m:=25) (n:=26) sieve_2938_2963 sieve_2963_2989
private def sieve_2989_3014_digits : List ℕ := [2990,2996,3002]
private theorem sieve_2989_3014 : (List.range' 2989 25).filter live = sieve_2989_3014_digits := by decide +kernel
private def sieve_3014_3040_digits : List ℕ := [3018,3036]
private theorem sieve_3014_3040 : (List.range' 3014 26).filter live = sieve_3014_3040_digits := by decide +kernel
private def sieve_2989_3040_digits : List ℕ := sieve_2989_3014_digits++sieve_3014_3040_digits
private theorem sieve_2989_3040 : (List.range' 2989 51).filter live = sieve_2989_3040_digits := join_filters (lo:=2989) (m:=25) (n:=26) sieve_2989_3014 sieve_3014_3040
private def sieve_2938_3040_digits : List ℕ := sieve_2938_2989_digits++sieve_2989_3040_digits
private theorem sieve_2938_3040 : (List.range' 2938 102).filter live = sieve_2938_3040_digits := join_filters (lo:=2938) (m:=51) (n:=51) sieve_2938_2989 sieve_2989_3040
private def sieve_2837_3040_digits : List ℕ := sieve_2837_2938_digits++sieve_2938_3040_digits
private theorem sieve_2837_3040 : (List.range' 2837 203).filter live = sieve_2837_3040_digits := join_filters (lo:=2837) (m:=101) (n:=102) sieve_2837_2938 sieve_2938_3040
private def sieve_3040_3065_digits : List ℕ := [3042,3050,3056,3060]
private theorem sieve_3040_3065 : (List.range' 3040 25).filter live = sieve_3040_3065_digits := by decide +kernel
private def sieve_3065_3090_digits : List ℕ := [3066,3072,3080,3086]
private theorem sieve_3065_3090 : (List.range' 3065 25).filter live = sieve_3065_3090_digits := by decide +kernel
private def sieve_3040_3090_digits : List ℕ := sieve_3040_3065_digits++sieve_3065_3090_digits
private theorem sieve_3040_3090 : (List.range' 3040 50).filter live = sieve_3040_3090_digits := join_filters (lo:=3040) (m:=25) (n:=25) sieve_3040_3065 sieve_3065_3090
private def sieve_3090_3115_digits : List ℕ := [3092,3098,3102,3108,3110]
private theorem sieve_3090_3115 : (List.range' 3090 25).filter live = sieve_3090_3115_digits := by decide +kernel
private def sieve_3115_3141_digits : List ℕ := [3122,3126,3128,3138]
private theorem sieve_3115_3141 : (List.range' 3115 26).filter live = sieve_3115_3141_digits := by decide +kernel
private def sieve_3090_3141_digits : List ℕ := sieve_3090_3115_digits++sieve_3115_3141_digits
private theorem sieve_3090_3141 : (List.range' 3090 51).filter live = sieve_3090_3141_digits := join_filters (lo:=3090) (m:=25) (n:=26) sieve_3090_3115 sieve_3115_3141
private def sieve_3040_3141_digits : List ℕ := sieve_3040_3090_digits++sieve_3090_3141_digits
private theorem sieve_3040_3141 : (List.range' 3040 101).filter live = sieve_3040_3141_digits := join_filters (lo:=3040) (m:=50) (n:=51) sieve_3040_3090 sieve_3090_3141
private def sieve_3141_3166_digits : List ℕ := [3152,3158]
private theorem sieve_3141_3166 : (List.range' 3141 25).filter live = sieve_3141_3166_digits := by decide +kernel
private def sieve_3166_3192_digits : List ℕ := [3168,3170,3176,3186]
private theorem sieve_3166_3192 : (List.range' 3166 26).filter live = sieve_3166_3192_digits := by decide +kernel
private def sieve_3141_3192_digits : List ℕ := sieve_3141_3166_digits++sieve_3166_3192_digits
private theorem sieve_3141_3192 : (List.range' 3141 51).filter live = sieve_3141_3192_digits := join_filters (lo:=3141) (m:=25) (n:=26) sieve_3141_3166 sieve_3166_3192
private def sieve_3192_3217_digits : List ℕ := [3192,3198,3200,3210,3212]
private theorem sieve_3192_3217 : (List.range' 3192 25).filter live = sieve_3192_3217_digits := by decide +kernel
private def sieve_3217_3243_digits : List ℕ := [3218,3222,3236,3240,3242]
private theorem sieve_3217_3243 : (List.range' 3217 26).filter live = sieve_3217_3243_digits := by decide +kernel
private def sieve_3192_3243_digits : List ℕ := sieve_3192_3217_digits++sieve_3217_3243_digits
private theorem sieve_3192_3243 : (List.range' 3192 51).filter live = sieve_3192_3243_digits := join_filters (lo:=3192) (m:=25) (n:=26) sieve_3192_3217 sieve_3217_3243
private def sieve_3141_3243_digits : List ℕ := sieve_3141_3192_digits++sieve_3192_3243_digits
private theorem sieve_3141_3243 : (List.range' 3141 102).filter live = sieve_3141_3243_digits := join_filters (lo:=3141) (m:=51) (n:=51) sieve_3141_3192 sieve_3192_3243
private def sieve_3040_3243_digits : List ℕ := sieve_3040_3141_digits++sieve_3141_3243_digits
private theorem sieve_3040_3243 : (List.range' 3040 203).filter live = sieve_3040_3243_digits := join_filters (lo:=3040) (m:=101) (n:=102) sieve_3040_3141 sieve_3141_3243
private def sieve_2837_3243_digits : List ℕ := sieve_2837_3040_digits++sieve_3040_3243_digits
private theorem sieve_2837_3243 : (List.range' 2837 406).filter live = sieve_2837_3243_digits := join_filters (lo:=2837) (m:=203) (n:=203) sieve_2837_3040 sieve_3040_3243
private def sieve_2432_3243_digits : List ℕ := sieve_2432_2837_digits++sieve_2837_3243_digits
private theorem sieve_2432_3243 : (List.range' 2432 811).filter live = sieve_2432_3243_digits := join_filters (lo:=2432) (m:=405) (n:=406) sieve_2432_2837 sieve_2837_3243
private def sieve_1621_3243_digits : List ℕ := sieve_1621_2432_digits++sieve_2432_3243_digits
private theorem sieve_1621_3243 : (List.range' 1621 1622).filter live = sieve_1621_3243_digits := join_filters (lo:=1621) (m:=811) (n:=811) sieve_1621_2432 sieve_2432_3243
private def sieve_0_3243_digits : List ℕ := sieve_0_1621_digits++sieve_1621_3243_digits
private theorem sieve_0_3243 : (List.range' 0 3243).filter live = sieve_0_3243_digits := join_filters (lo:=0) (m:=1621) (n:=1622) sieve_0_1621 sieve_1621_3243

theorem base_wheel :
    (List.range 3243).filter (fun j => (start+j).gcd (primorial 113)==1) = offsets := by
  rw [primorial_check,List.range_eq_range']
  change (List.range' 0 3243).filter live = offsets
  rw [sieve_0_3243]
  decide +kernel

private theorem prime_test {n : ℕ} (hn : 56<n) (hm : n<3244) :
    n.Prime ↔ n.Coprime (primorial 56) := by
  constructor
  · intro p
    exact p.coprime_iff_not_dvd.mpr (fun d => (Nat.not_le.mpr hn) (p.dvd_primorial_iff.mp d))
  · intro cop
    by_contra bad
    have bound := Nat.minFac_sq_le_self (by omega : 0<n) bad
    have small : n.minFac≤56 := by
      by_contra! h
      have big := Nat.pow_le_pow_left (by omega : 57≤n.minFac) 2
      omega
    have p := Nat.minFac_prime (by omega : n≠1)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨n.minFac,p,Nat.minFac_dvd n,p.dvd_primorial_iff.mpr small⟩) cop

private theorem small_primorial : primorial 56=32589158477190044730 := by decide +kernel
private def isPrimeHere (k : ℕ) := if k≤56 then decide k.Prime else decide (k.gcd 32589158477190044730 = 1)

private theorem sieve_correct (n : ℕ) (h : n < 3244) :
    decide n.Prime = isPrimeHere n := by
  by_cases small : n≤56
  · simp [isPrimeHere,small]
  · have iff := prime_test (by omega : 56<n) h
    simp only [isPrimeHere,if_neg small]
    rw [←small_primorial]
    simp [iff,Nat.Coprime]

private theorem count_ext {l : List ℕ} {p q : ℕ → Bool} (h : ∀ k ∈ l, p k=q k) :
    l.countP p=l.countP q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons]
    rw [h a (by simp),ih (fun b hb => h b (by simp [hb]))]

private theorem count_append {lo m n a b : ℕ}
    (left : (List.range' lo m).countP isPrimeHere=a)
    (right : (List.range' (lo+m) n).countP isPrimeHere=b) :
    (List.range' lo (m+n)).countP isPrimeHere=a+b := by
  have split : List.range' lo m ++ List.range' (lo+m) n = List.range' lo (m+n) := by
    exact List.range'_append_1
  rw [←split,List.countP_append,left,right]
private theorem countBlock_0_25 : (List.range' 0 25).countP isPrimeHere=9 := by decide +kernel
private theorem countBlock_25_50 : (List.range' 25 25).countP isPrimeHere=6 := by decide +kernel
private theorem countBlock_0_50 : (List.range' 0 50).countP isPrimeHere=15 := count_append (lo:=0) (m:=25) (n:=25) countBlock_0_25 countBlock_25_50
private theorem countBlock_50_75 : (List.range' 50 25).countP isPrimeHere=6 := by decide +kernel
private theorem countBlock_75_101 : (List.range' 75 26).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_50_101 : (List.range' 50 51).countP isPrimeHere=10 := count_append (lo:=50) (m:=25) (n:=26) countBlock_50_75 countBlock_75_101
private theorem countBlock_0_101 : (List.range' 0 101).countP isPrimeHere=25 := count_append (lo:=0) (m:=50) (n:=51) countBlock_0_50 countBlock_50_101
private theorem countBlock_101_126 : (List.range' 101 25).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_126_151 : (List.range' 126 25).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_101_151 : (List.range' 101 50).countP isPrimeHere=10 := count_append (lo:=101) (m:=25) (n:=25) countBlock_101_126 countBlock_126_151
private theorem countBlock_151_176 : (List.range' 151 25).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_176_202 : (List.range' 176 26).countP isPrimeHere=6 := by decide +kernel
private theorem countBlock_151_202 : (List.range' 151 51).countP isPrimeHere=11 := count_append (lo:=151) (m:=25) (n:=26) countBlock_151_176 countBlock_176_202
private theorem countBlock_101_202 : (List.range' 101 101).countP isPrimeHere=21 := count_append (lo:=101) (m:=50) (n:=51) countBlock_101_151 countBlock_151_202
private theorem countBlock_0_202 : (List.range' 0 202).countP isPrimeHere=46 := count_append (lo:=0) (m:=101) (n:=101) countBlock_0_101 countBlock_101_202
private theorem countBlock_202_227 : (List.range' 202 25).countP isPrimeHere=2 := by decide +kernel
private theorem countBlock_227_252 : (List.range' 227 25).countP isPrimeHere=6 := by decide +kernel
private theorem countBlock_202_252 : (List.range' 202 50).countP isPrimeHere=8 := count_append (lo:=202) (m:=25) (n:=25) countBlock_202_227 countBlock_227_252
private theorem countBlock_252_277 : (List.range' 252 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_277_303 : (List.range' 277 26).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_252_303 : (List.range' 252 51).countP isPrimeHere=8 := count_append (lo:=252) (m:=25) (n:=26) countBlock_252_277 countBlock_277_303
private theorem countBlock_202_303 : (List.range' 202 101).countP isPrimeHere=16 := count_append (lo:=202) (m:=50) (n:=51) countBlock_202_252 countBlock_252_303
private theorem countBlock_303_328 : (List.range' 303 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_328_354 : (List.range' 328 26).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_303_354 : (List.range' 303 51).countP isPrimeHere=9 := count_append (lo:=303) (m:=25) (n:=26) countBlock_303_328 countBlock_328_354
private theorem countBlock_354_379 : (List.range' 354 25).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_379_405 : (List.range' 379 26).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_354_405 : (List.range' 354 51).countP isPrimeHere=8 := count_append (lo:=354) (m:=25) (n:=26) countBlock_354_379 countBlock_379_405
private theorem countBlock_303_405 : (List.range' 303 102).countP isPrimeHere=17 := count_append (lo:=303) (m:=51) (n:=51) countBlock_303_354 countBlock_354_405
private theorem countBlock_202_405 : (List.range' 202 203).countP isPrimeHere=33 := count_append (lo:=202) (m:=101) (n:=102) countBlock_202_303 countBlock_303_405
private theorem countBlock_0_405 : (List.range' 0 405).countP isPrimeHere=79 := count_append (lo:=0) (m:=202) (n:=203) countBlock_0_202 countBlock_202_405
private theorem countBlock_405_430 : (List.range' 405 25).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_430_455 : (List.range' 430 25).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_405_455 : (List.range' 405 50).countP isPrimeHere=8 := count_append (lo:=405) (m:=25) (n:=25) countBlock_405_430 countBlock_430_455
private theorem countBlock_455_480 : (List.range' 455 25).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_480_506 : (List.range' 480 26).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_455_506 : (List.range' 455 51).countP isPrimeHere=9 := count_append (lo:=455) (m:=25) (n:=26) countBlock_455_480 countBlock_480_506
private theorem countBlock_405_506 : (List.range' 405 101).countP isPrimeHere=17 := count_append (lo:=405) (m:=50) (n:=51) countBlock_405_455 countBlock_455_506
private theorem countBlock_506_531 : (List.range' 506 25).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_531_557 : (List.range' 531 26).countP isPrimeHere=2 := by decide +kernel
private theorem countBlock_506_557 : (List.range' 506 51).countP isPrimeHere=5 := count_append (lo:=506) (m:=25) (n:=26) countBlock_506_531 countBlock_531_557
private theorem countBlock_557_582 : (List.range' 557 25).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_582_608 : (List.range' 582 26).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_557_608 : (List.range' 557 51).countP isPrimeHere=10 := count_append (lo:=557) (m:=25) (n:=26) countBlock_557_582 countBlock_582_608
private theorem countBlock_506_608 : (List.range' 506 102).countP isPrimeHere=15 := count_append (lo:=506) (m:=51) (n:=51) countBlock_506_557 countBlock_557_608
private theorem countBlock_405_608 : (List.range' 405 203).countP isPrimeHere=32 := count_append (lo:=405) (m:=101) (n:=102) countBlock_405_506 countBlock_506_608
private theorem countBlock_608_633 : (List.range' 608 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_633_658 : (List.range' 633 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_608_658 : (List.range' 608 50).countP isPrimeHere=8 := count_append (lo:=608) (m:=25) (n:=25) countBlock_608_633 countBlock_633_658
private theorem countBlock_658_683 : (List.range' 658 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_683_709 : (List.range' 683 26).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_658_709 : (List.range' 658 51).countP isPrimeHere=7 := count_append (lo:=658) (m:=25) (n:=26) countBlock_658_683 countBlock_683_709
private theorem countBlock_608_709 : (List.range' 608 101).countP isPrimeHere=15 := count_append (lo:=608) (m:=50) (n:=51) countBlock_608_658 countBlock_658_709
private theorem countBlock_709_734 : (List.range' 709 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_734_760 : (List.range' 734 26).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_709_760 : (List.range' 709 51).countP isPrimeHere=8 := count_append (lo:=709) (m:=25) (n:=26) countBlock_709_734 countBlock_734_760
private theorem countBlock_760_785 : (List.range' 760 25).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_785_811 : (List.range' 785 26).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_760_811 : (List.range' 760 51).countP isPrimeHere=6 := count_append (lo:=760) (m:=25) (n:=26) countBlock_760_785 countBlock_785_811
private theorem countBlock_709_811 : (List.range' 709 102).countP isPrimeHere=14 := count_append (lo:=709) (m:=51) (n:=51) countBlock_709_760 countBlock_760_811
private theorem countBlock_608_811 : (List.range' 608 203).countP isPrimeHere=29 := count_append (lo:=608) (m:=101) (n:=102) countBlock_608_709 countBlock_709_811
private theorem countBlock_405_811 : (List.range' 405 406).countP isPrimeHere=61 := count_append (lo:=405) (m:=203) (n:=203) countBlock_405_608 countBlock_608_811
private theorem countBlock_0_811 : (List.range' 0 811).countP isPrimeHere=140 := count_append (lo:=0) (m:=405) (n:=406) countBlock_0_405 countBlock_405_811
private theorem countBlock_811_836 : (List.range' 811 25).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_836_861 : (List.range' 836 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_811_861 : (List.range' 811 50).countP isPrimeHere=9 := count_append (lo:=811) (m:=25) (n:=25) countBlock_811_836 countBlock_836_861
private theorem countBlock_861_886 : (List.range' 861 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_886_912 : (List.range' 886 26).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_861_912 : (List.range' 861 51).countP isPrimeHere=7 := count_append (lo:=861) (m:=25) (n:=26) countBlock_861_886 countBlock_886_912
private theorem countBlock_811_912 : (List.range' 811 101).countP isPrimeHere=16 := count_append (lo:=811) (m:=50) (n:=51) countBlock_811_861 countBlock_861_912
private theorem countBlock_912_937 : (List.range' 912 25).countP isPrimeHere=2 := by decide +kernel
private theorem countBlock_937_962 : (List.range' 937 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_912_962 : (List.range' 912 50).countP isPrimeHere=6 := count_append (lo:=912) (m:=25) (n:=25) countBlock_912_937 countBlock_937_962
private theorem countBlock_962_987 : (List.range' 962 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_987_1013 : (List.range' 987 26).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_962_1013 : (List.range' 962 51).countP isPrimeHere=7 := count_append (lo:=962) (m:=25) (n:=26) countBlock_962_987 countBlock_987_1013
private theorem countBlock_912_1013 : (List.range' 912 101).countP isPrimeHere=13 := count_append (lo:=912) (m:=50) (n:=51) countBlock_912_962 countBlock_962_1013
private theorem countBlock_811_1013 : (List.range' 811 202).countP isPrimeHere=29 := count_append (lo:=811) (m:=101) (n:=101) countBlock_811_912 countBlock_912_1013
private theorem countBlock_1013_1038 : (List.range' 1013 25).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_1038_1063 : (List.range' 1038 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_1013_1063 : (List.range' 1013 50).countP isPrimeHere=9 := count_append (lo:=1013) (m:=25) (n:=25) countBlock_1013_1038 countBlock_1038_1063
private theorem countBlock_1063_1088 : (List.range' 1063 25).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_1088_1114 : (List.range' 1088 26).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_1063_1114 : (List.range' 1063 51).countP isPrimeHere=8 := count_append (lo:=1063) (m:=25) (n:=26) countBlock_1063_1088 countBlock_1088_1114
private theorem countBlock_1013_1114 : (List.range' 1013 101).countP isPrimeHere=17 := count_append (lo:=1013) (m:=50) (n:=51) countBlock_1013_1063 countBlock_1063_1114
private theorem countBlock_1114_1139 : (List.range' 1114 25).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_1139_1165 : (List.range' 1139 26).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_1114_1165 : (List.range' 1114 51).countP isPrimeHere=6 := count_append (lo:=1114) (m:=25) (n:=26) countBlock_1114_1139 countBlock_1139_1165
private theorem countBlock_1165_1190 : (List.range' 1165 25).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_1190_1216 : (List.range' 1190 26).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_1165_1216 : (List.range' 1165 51).countP isPrimeHere=6 := count_append (lo:=1165) (m:=25) (n:=26) countBlock_1165_1190 countBlock_1190_1216
private theorem countBlock_1114_1216 : (List.range' 1114 102).countP isPrimeHere=12 := count_append (lo:=1114) (m:=51) (n:=51) countBlock_1114_1165 countBlock_1165_1216
private theorem countBlock_1013_1216 : (List.range' 1013 203).countP isPrimeHere=29 := count_append (lo:=1013) (m:=101) (n:=102) countBlock_1013_1114 countBlock_1114_1216
private theorem countBlock_811_1216 : (List.range' 811 405).countP isPrimeHere=58 := count_append (lo:=811) (m:=202) (n:=203) countBlock_811_1013 countBlock_1013_1216
private theorem countBlock_1216_1241 : (List.range' 1216 25).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_1241_1266 : (List.range' 1241 25).countP isPrimeHere=2 := by decide +kernel
private theorem countBlock_1216_1266 : (List.range' 1216 50).countP isPrimeHere=7 := count_append (lo:=1216) (m:=25) (n:=25) countBlock_1216_1241 countBlock_1241_1266
private theorem countBlock_1266_1291 : (List.range' 1266 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_1291_1317 : (List.range' 1291 26).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_1266_1317 : (List.range' 1266 51).countP isPrimeHere=9 := count_append (lo:=1266) (m:=25) (n:=26) countBlock_1266_1291 countBlock_1291_1317
private theorem countBlock_1216_1317 : (List.range' 1216 101).countP isPrimeHere=16 := count_append (lo:=1216) (m:=50) (n:=51) countBlock_1216_1266 countBlock_1266_1317
private theorem countBlock_1317_1342 : (List.range' 1317 25).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_1342_1368 : (List.range' 1342 26).countP isPrimeHere=2 := by decide +kernel
private theorem countBlock_1317_1368 : (List.range' 1317 51).countP isPrimeHere=5 := count_append (lo:=1317) (m:=25) (n:=26) countBlock_1317_1342 countBlock_1342_1368
private theorem countBlock_1368_1393 : (List.range' 1368 25).countP isPrimeHere=2 := by decide +kernel
private theorem countBlock_1393_1419 : (List.range' 1393 26).countP isPrimeHere=2 := by decide +kernel
private theorem countBlock_1368_1419 : (List.range' 1368 51).countP isPrimeHere=4 := count_append (lo:=1368) (m:=25) (n:=26) countBlock_1368_1393 countBlock_1393_1419
private theorem countBlock_1317_1419 : (List.range' 1317 102).countP isPrimeHere=9 := count_append (lo:=1317) (m:=51) (n:=51) countBlock_1317_1368 countBlock_1368_1419
private theorem countBlock_1216_1419 : (List.range' 1216 203).countP isPrimeHere=25 := count_append (lo:=1216) (m:=101) (n:=102) countBlock_1216_1317 countBlock_1317_1419
private theorem countBlock_1419_1444 : (List.range' 1419 25).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_1444_1469 : (List.range' 1444 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_1419_1469 : (List.range' 1419 50).countP isPrimeHere=9 := count_append (lo:=1419) (m:=25) (n:=25) countBlock_1419_1444 countBlock_1444_1469
private theorem countBlock_1469_1494 : (List.range' 1469 25).countP isPrimeHere=6 := by decide +kernel
private theorem countBlock_1494_1520 : (List.range' 1494 26).countP isPrimeHere=2 := by decide +kernel
private theorem countBlock_1469_1520 : (List.range' 1469 51).countP isPrimeHere=8 := count_append (lo:=1469) (m:=25) (n:=26) countBlock_1469_1494 countBlock_1494_1520
private theorem countBlock_1419_1520 : (List.range' 1419 101).countP isPrimeHere=17 := count_append (lo:=1419) (m:=50) (n:=51) countBlock_1419_1469 countBlock_1469_1520
private theorem countBlock_1520_1545 : (List.range' 1520 25).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_1545_1571 : (List.range' 1545 26).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_1520_1571 : (List.range' 1520 51).countP isPrimeHere=7 := count_append (lo:=1520) (m:=25) (n:=26) countBlock_1520_1545 countBlock_1545_1571
private theorem countBlock_1571_1596 : (List.range' 1571 25).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_1596_1622 : (List.range' 1596 26).countP isPrimeHere=7 := by decide +kernel
private theorem countBlock_1571_1622 : (List.range' 1571 51).countP isPrimeHere=10 := count_append (lo:=1571) (m:=25) (n:=26) countBlock_1571_1596 countBlock_1596_1622
private theorem countBlock_1520_1622 : (List.range' 1520 102).countP isPrimeHere=17 := count_append (lo:=1520) (m:=51) (n:=51) countBlock_1520_1571 countBlock_1571_1622
private theorem countBlock_1419_1622 : (List.range' 1419 203).countP isPrimeHere=34 := count_append (lo:=1419) (m:=101) (n:=102) countBlock_1419_1520 countBlock_1520_1622
private theorem countBlock_1216_1622 : (List.range' 1216 406).countP isPrimeHere=59 := count_append (lo:=1216) (m:=203) (n:=203) countBlock_1216_1419 countBlock_1419_1622
private theorem countBlock_811_1622 : (List.range' 811 811).countP isPrimeHere=117 := count_append (lo:=811) (m:=405) (n:=406) countBlock_811_1216 countBlock_1216_1622
private theorem countBlock_0_1622 : (List.range' 0 1622).countP isPrimeHere=257 := count_append (lo:=0) (m:=811) (n:=811) countBlock_0_811 countBlock_811_1622
private theorem countBlock_1622_1647 : (List.range' 1622 25).countP isPrimeHere=2 := by decide +kernel
private theorem countBlock_1647_1672 : (List.range' 1647 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_1622_1672 : (List.range' 1622 50).countP isPrimeHere=6 := count_append (lo:=1622) (m:=25) (n:=25) countBlock_1622_1647 countBlock_1647_1672
private theorem countBlock_1672_1697 : (List.range' 1672 25).countP isPrimeHere=1 := by decide +kernel
private theorem countBlock_1697_1723 : (List.range' 1697 26).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_1672_1723 : (List.range' 1672 51).countP isPrimeHere=5 := count_append (lo:=1672) (m:=25) (n:=26) countBlock_1672_1697 countBlock_1697_1723
private theorem countBlock_1622_1723 : (List.range' 1622 101).countP isPrimeHere=11 := count_append (lo:=1622) (m:=50) (n:=51) countBlock_1622_1672 countBlock_1672_1723
private theorem countBlock_1723_1748 : (List.range' 1723 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_1748_1773 : (List.range' 1748 25).countP isPrimeHere=2 := by decide +kernel
private theorem countBlock_1723_1773 : (List.range' 1723 50).countP isPrimeHere=6 := count_append (lo:=1723) (m:=25) (n:=25) countBlock_1723_1748 countBlock_1748_1773
private theorem countBlock_1773_1798 : (List.range' 1773 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_1798_1824 : (List.range' 1798 26).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_1773_1824 : (List.range' 1773 51).countP isPrimeHere=7 := count_append (lo:=1773) (m:=25) (n:=26) countBlock_1773_1798 countBlock_1798_1824
private theorem countBlock_1723_1824 : (List.range' 1723 101).countP isPrimeHere=13 := count_append (lo:=1723) (m:=50) (n:=51) countBlock_1723_1773 countBlock_1773_1824
private theorem countBlock_1622_1824 : (List.range' 1622 202).countP isPrimeHere=24 := count_append (lo:=1622) (m:=101) (n:=101) countBlock_1622_1723 countBlock_1723_1824
private theorem countBlock_1824_1849 : (List.range' 1824 25).countP isPrimeHere=2 := by decide +kernel
private theorem countBlock_1849_1874 : (List.range' 1849 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_1824_1874 : (List.range' 1824 50).countP isPrimeHere=6 := count_append (lo:=1824) (m:=25) (n:=25) countBlock_1824_1849 countBlock_1849_1874
private theorem countBlock_1874_1899 : (List.range' 1874 25).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_1899_1925 : (List.range' 1899 26).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_1874_1925 : (List.range' 1874 51).countP isPrimeHere=6 := count_append (lo:=1874) (m:=25) (n:=26) countBlock_1874_1899 countBlock_1899_1925
private theorem countBlock_1824_1925 : (List.range' 1824 101).countP isPrimeHere=12 := count_append (lo:=1824) (m:=50) (n:=51) countBlock_1824_1874 countBlock_1874_1925
private theorem countBlock_1925_1950 : (List.range' 1925 25).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_1950_1976 : (List.range' 1950 26).countP isPrimeHere=2 := by decide +kernel
private theorem countBlock_1925_1976 : (List.range' 1925 51).countP isPrimeHere=5 := count_append (lo:=1925) (m:=25) (n:=26) countBlock_1925_1950 countBlock_1950_1976
private theorem countBlock_1976_2001 : (List.range' 1976 25).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_2001_2027 : (List.range' 2001 26).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_1976_2027 : (List.range' 1976 51).countP isPrimeHere=8 := count_append (lo:=1976) (m:=25) (n:=26) countBlock_1976_2001 countBlock_2001_2027
private theorem countBlock_1925_2027 : (List.range' 1925 102).countP isPrimeHere=13 := count_append (lo:=1925) (m:=51) (n:=51) countBlock_1925_1976 countBlock_1976_2027
private theorem countBlock_1824_2027 : (List.range' 1824 203).countP isPrimeHere=25 := count_append (lo:=1824) (m:=101) (n:=102) countBlock_1824_1925 countBlock_1925_2027
private theorem countBlock_1622_2027 : (List.range' 1622 405).countP isPrimeHere=49 := count_append (lo:=1622) (m:=202) (n:=203) countBlock_1622_1824 countBlock_1824_2027
private theorem countBlock_2027_2052 : (List.range' 2027 25).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_2052_2077 : (List.range' 2052 25).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_2027_2077 : (List.range' 2027 50).countP isPrimeHere=6 := count_append (lo:=2027) (m:=25) (n:=25) countBlock_2027_2052 countBlock_2052_2077
private theorem countBlock_2077_2102 : (List.range' 2077 25).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_2102_2128 : (List.range' 2102 26).countP isPrimeHere=2 := by decide +kernel
private theorem countBlock_2077_2128 : (List.range' 2077 51).countP isPrimeHere=7 := count_append (lo:=2077) (m:=25) (n:=26) countBlock_2077_2102 countBlock_2102_2128
private theorem countBlock_2027_2128 : (List.range' 2027 101).countP isPrimeHere=13 := count_append (lo:=2027) (m:=50) (n:=51) countBlock_2027_2077 countBlock_2077_2128
private theorem countBlock_2128_2153 : (List.range' 2128 25).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_2153_2179 : (List.range' 2153 26).countP isPrimeHere=2 := by decide +kernel
private theorem countBlock_2128_2179 : (List.range' 2128 51).countP isPrimeHere=7 := count_append (lo:=2128) (m:=25) (n:=26) countBlock_2128_2153 countBlock_2153_2179
private theorem countBlock_2179_2204 : (List.range' 2179 25).countP isPrimeHere=2 := by decide +kernel
private theorem countBlock_2204_2230 : (List.range' 2204 26).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_2179_2230 : (List.range' 2179 51).countP isPrimeHere=5 := count_append (lo:=2179) (m:=25) (n:=26) countBlock_2179_2204 countBlock_2204_2230
private theorem countBlock_2128_2230 : (List.range' 2128 102).countP isPrimeHere=12 := count_append (lo:=2128) (m:=51) (n:=51) countBlock_2128_2179 countBlock_2179_2230
private theorem countBlock_2027_2230 : (List.range' 2027 203).countP isPrimeHere=25 := count_append (lo:=2027) (m:=101) (n:=102) countBlock_2027_2128 countBlock_2128_2230
private theorem countBlock_2230_2255 : (List.range' 2230 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_2255_2280 : (List.range' 2255 25).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_2230_2280 : (List.range' 2230 50).countP isPrimeHere=7 := count_append (lo:=2230) (m:=25) (n:=25) countBlock_2230_2255 countBlock_2255_2280
private theorem countBlock_2280_2305 : (List.range' 2280 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_2305_2331 : (List.range' 2305 26).countP isPrimeHere=2 := by decide +kernel
private theorem countBlock_2280_2331 : (List.range' 2280 51).countP isPrimeHere=6 := count_append (lo:=2280) (m:=25) (n:=26) countBlock_2280_2305 countBlock_2305_2331
private theorem countBlock_2230_2331 : (List.range' 2230 101).countP isPrimeHere=13 := count_append (lo:=2230) (m:=50) (n:=51) countBlock_2230_2280 countBlock_2280_2331
private theorem countBlock_2331_2356 : (List.range' 2331 25).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_2356_2382 : (List.range' 2356 26).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_2331_2382 : (List.range' 2331 51).countP isPrimeHere=9 := count_append (lo:=2331) (m:=25) (n:=26) countBlock_2331_2356 countBlock_2356_2382
private theorem countBlock_2382_2407 : (List.range' 2382 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_2407_2433 : (List.range' 2407 26).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_2382_2433 : (List.range' 2382 51).countP isPrimeHere=7 := count_append (lo:=2382) (m:=25) (n:=26) countBlock_2382_2407 countBlock_2407_2433
private theorem countBlock_2331_2433 : (List.range' 2331 102).countP isPrimeHere=16 := count_append (lo:=2331) (m:=51) (n:=51) countBlock_2331_2382 countBlock_2382_2433
private theorem countBlock_2230_2433 : (List.range' 2230 203).countP isPrimeHere=29 := count_append (lo:=2230) (m:=101) (n:=102) countBlock_2230_2331 countBlock_2331_2433
private theorem countBlock_2027_2433 : (List.range' 2027 406).countP isPrimeHere=54 := count_append (lo:=2027) (m:=203) (n:=203) countBlock_2027_2230 countBlock_2230_2433
private theorem countBlock_1622_2433 : (List.range' 1622 811).countP isPrimeHere=103 := count_append (lo:=1622) (m:=405) (n:=406) countBlock_1622_2027 countBlock_2027_2433
private theorem countBlock_2433_2458 : (List.range' 2433 25).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_2458_2483 : (List.range' 2458 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_2433_2483 : (List.range' 2433 50).countP isPrimeHere=7 := count_append (lo:=2433) (m:=25) (n:=25) countBlock_2433_2458 countBlock_2458_2483
private theorem countBlock_2483_2508 : (List.range' 2483 25).countP isPrimeHere=1 := by decide +kernel
private theorem countBlock_2508_2534 : (List.range' 2508 26).countP isPrimeHere=2 := by decide +kernel
private theorem countBlock_2483_2534 : (List.range' 2483 51).countP isPrimeHere=3 := count_append (lo:=2483) (m:=25) (n:=26) countBlock_2483_2508 countBlock_2508_2534
private theorem countBlock_2433_2534 : (List.range' 2433 101).countP isPrimeHere=10 := count_append (lo:=2433) (m:=50) (n:=51) countBlock_2433_2483 countBlock_2483_2534
private theorem countBlock_2534_2559 : (List.range' 2534 25).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_2559_2584 : (List.range' 2559 25).countP isPrimeHere=1 := by decide +kernel
private theorem countBlock_2534_2584 : (List.range' 2534 50).countP isPrimeHere=6 := count_append (lo:=2534) (m:=25) (n:=25) countBlock_2534_2559 countBlock_2559_2584
private theorem countBlock_2584_2609 : (List.range' 2584 25).countP isPrimeHere=2 := by decide +kernel
private theorem countBlock_2609_2635 : (List.range' 2609 26).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_2584_2635 : (List.range' 2584 51).countP isPrimeHere=6 := count_append (lo:=2584) (m:=25) (n:=26) countBlock_2584_2609 countBlock_2609_2635
private theorem countBlock_2534_2635 : (List.range' 2534 101).countP isPrimeHere=12 := count_append (lo:=2534) (m:=50) (n:=51) countBlock_2534_2584 countBlock_2584_2635
private theorem countBlock_2433_2635 : (List.range' 2433 202).countP isPrimeHere=22 := count_append (lo:=2433) (m:=101) (n:=101) countBlock_2433_2534 countBlock_2534_2635
private theorem countBlock_2635_2660 : (List.range' 2635 25).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_2660_2685 : (List.range' 2660 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_2635_2685 : (List.range' 2635 50).countP isPrimeHere=7 := count_append (lo:=2635) (m:=25) (n:=25) countBlock_2635_2660 countBlock_2660_2685
private theorem countBlock_2685_2710 : (List.range' 2685 25).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_2710_2736 : (List.range' 2710 26).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_2685_2736 : (List.range' 2685 51).countP isPrimeHere=10 := count_append (lo:=2685) (m:=25) (n:=26) countBlock_2685_2710 countBlock_2710_2736
private theorem countBlock_2635_2736 : (List.range' 2635 101).countP isPrimeHere=17 := count_append (lo:=2635) (m:=50) (n:=51) countBlock_2635_2685 countBlock_2685_2736
private theorem countBlock_2736_2761 : (List.range' 2736 25).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_2761_2787 : (List.range' 2761 26).countP isPrimeHere=2 := by decide +kernel
private theorem countBlock_2736_2787 : (List.range' 2736 51).countP isPrimeHere=5 := count_append (lo:=2736) (m:=25) (n:=26) countBlock_2736_2761 countBlock_2761_2787
private theorem countBlock_2787_2812 : (List.range' 2787 25).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_2812_2838 : (List.range' 2812 26).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_2787_2838 : (List.range' 2787 51).countP isPrimeHere=8 := count_append (lo:=2787) (m:=25) (n:=26) countBlock_2787_2812 countBlock_2812_2838
private theorem countBlock_2736_2838 : (List.range' 2736 102).countP isPrimeHere=13 := count_append (lo:=2736) (m:=51) (n:=51) countBlock_2736_2787 countBlock_2787_2838
private theorem countBlock_2635_2838 : (List.range' 2635 203).countP isPrimeHere=30 := count_append (lo:=2635) (m:=101) (n:=102) countBlock_2635_2736 countBlock_2736_2838
private theorem countBlock_2433_2838 : (List.range' 2433 405).countP isPrimeHere=52 := count_append (lo:=2433) (m:=202) (n:=203) countBlock_2433_2635 countBlock_2635_2838
private theorem countBlock_2838_2863 : (List.range' 2838 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_2863_2888 : (List.range' 2863 25).countP isPrimeHere=2 := by decide +kernel
private theorem countBlock_2838_2888 : (List.range' 2838 50).countP isPrimeHere=6 := count_append (lo:=2838) (m:=25) (n:=25) countBlock_2838_2863 countBlock_2863_2888
private theorem countBlock_2888_2913 : (List.range' 2888 25).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_2913_2939 : (List.range' 2913 26).countP isPrimeHere=2 := by decide +kernel
private theorem countBlock_2888_2939 : (List.range' 2888 51).countP isPrimeHere=5 := count_append (lo:=2888) (m:=25) (n:=26) countBlock_2888_2913 countBlock_2913_2939
private theorem countBlock_2838_2939 : (List.range' 2838 101).countP isPrimeHere=11 := count_append (lo:=2838) (m:=50) (n:=51) countBlock_2838_2888 countBlock_2888_2939
private theorem countBlock_2939_2964 : (List.range' 2939 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_2964_2990 : (List.range' 2964 26).countP isPrimeHere=2 := by decide +kernel
private theorem countBlock_2939_2990 : (List.range' 2939 51).countP isPrimeHere=6 := count_append (lo:=2939) (m:=25) (n:=26) countBlock_2939_2964 countBlock_2964_2990
private theorem countBlock_2990_3015 : (List.range' 2990 25).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_3015_3041 : (List.range' 3015 26).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_2990_3041 : (List.range' 2990 51).countP isPrimeHere=6 := count_append (lo:=2990) (m:=25) (n:=26) countBlock_2990_3015 countBlock_3015_3041
private theorem countBlock_2939_3041 : (List.range' 2939 102).countP isPrimeHere=12 := count_append (lo:=2939) (m:=51) (n:=51) countBlock_2939_2990 countBlock_2990_3041
private theorem countBlock_2838_3041 : (List.range' 2838 203).countP isPrimeHere=23 := count_append (lo:=2838) (m:=101) (n:=102) countBlock_2838_2939 countBlock_2939_3041
private theorem countBlock_3041_3066 : (List.range' 3041 25).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_3066_3091 : (List.range' 3066 25).countP isPrimeHere=4 := by decide +kernel
private theorem countBlock_3041_3091 : (List.range' 3041 50).countP isPrimeHere=7 := count_append (lo:=3041) (m:=25) (n:=25) countBlock_3041_3066 countBlock_3066_3091
private theorem countBlock_3091_3116 : (List.range' 3091 25).countP isPrimeHere=1 := by decide +kernel
private theorem countBlock_3116_3142 : (List.range' 3116 26).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_3091_3142 : (List.range' 3091 51).countP isPrimeHere=4 := count_append (lo:=3091) (m:=25) (n:=26) countBlock_3091_3116 countBlock_3116_3142
private theorem countBlock_3041_3142 : (List.range' 3041 101).countP isPrimeHere=11 := count_append (lo:=3041) (m:=50) (n:=51) countBlock_3041_3091 countBlock_3091_3142
private theorem countBlock_3142_3167 : (List.range' 3142 25).countP isPrimeHere=1 := by decide +kernel
private theorem countBlock_3167_3193 : (List.range' 3167 26).countP isPrimeHere=5 := by decide +kernel
private theorem countBlock_3142_3193 : (List.range' 3142 51).countP isPrimeHere=6 := count_append (lo:=3142) (m:=25) (n:=26) countBlock_3142_3167 countBlock_3167_3193
private theorem countBlock_3193_3218 : (List.range' 3193 25).countP isPrimeHere=3 := by decide +kernel
private theorem countBlock_3218_3244 : (List.range' 3218 26).countP isPrimeHere=2 := by decide +kernel
private theorem countBlock_3193_3244 : (List.range' 3193 51).countP isPrimeHere=5 := count_append (lo:=3193) (m:=25) (n:=26) countBlock_3193_3218 countBlock_3218_3244
private theorem countBlock_3142_3244 : (List.range' 3142 102).countP isPrimeHere=11 := count_append (lo:=3142) (m:=51) (n:=51) countBlock_3142_3193 countBlock_3193_3244
private theorem countBlock_3041_3244 : (List.range' 3041 203).countP isPrimeHere=22 := count_append (lo:=3041) (m:=101) (n:=102) countBlock_3041_3142 countBlock_3142_3244
private theorem countBlock_2838_3244 : (List.range' 2838 406).countP isPrimeHere=45 := count_append (lo:=2838) (m:=203) (n:=203) countBlock_2838_3041 countBlock_3041_3244
private theorem countBlock_2433_3244 : (List.range' 2433 811).countP isPrimeHere=97 := count_append (lo:=2433) (m:=405) (n:=406) countBlock_2433_2838 countBlock_2838_3244
private theorem countBlock_1622_3244 : (List.range' 1622 1622).countP isPrimeHere=200 := count_append (lo:=1622) (m:=811) (n:=811) countBlock_1622_2433 countBlock_2433_3244
private theorem countBlock_0_3244 : (List.range' 0 3244).countP isPrimeHere=457 := count_append (lo:=0) (m:=1622) (n:=1622) countBlock_0_1622 countBlock_1622_3244

theorem prime_count : Nat.primeCounting 3243=457 := by
  change (List.range 3244).countP (fun n => decide n.Prime)=457
  rw [count_ext (q:=isPrimeHere) (fun n hn => sieve_correct n (List.mem_range.mp hn)),List.range_eq_range']
  exact countBlock_0_3244
end RoughAtlas

namespace RoughPatterns
open RoughAtlas

private theorem rough_primorial {B n : ℕ} : Rough B n ↔ n.Coprime (primorial B) := by
  constructor
  · intro h
    by_contra no
    obtain ⟨p,hp,hn,hf⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
    exact h p hp (hp.dvd_primorial_iff.mp hf) hn
  · intro h p hp le hit
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hit,hp.dvd_primorial_iff.mpr le⟩) h

theorem admissible_460 : Admissible offsets.toFinset := by
  intro p prime
  by_cases h : p ≤ 460
  · obtain ⟨r,hr⟩ := safe_small p prime h
    exact ⟨r,fun a ha => hr a (List.mem_toFinset.mp ha)⟩
  · exact safe_large _ p (by rw [card_offsets]; omega)

private theorem seed_460 (a : ℕ) (ha : a≤3242) :
    Rough 113 (start+a) ↔ a∈offsets.toFinset := by
  rw [rough_primorial,List.mem_toFinset,←base_wheel,List.mem_filter]
  simp [List.mem_range,show a<3243 by omega,Nat.Coprime]

theorem depth_necessary (B x : ℕ) (exactPattern : ∀ a ≤ 3242, Rough B (x+a) ↔ a∈offsets.toFinset) :
    113 ≤ B := by
  by_contra! small
  have survives : Rough B (x+1482) := by
    intro p prime pB hits
    obtain ⟨a,ha,he⟩ := protected_offset p prime (by omega)
    have good := (exactPattern a (in_window a ha)).mpr (List.mem_toFinset.mpr ha)
    exact good p prime pB (((he.add_left x).dvd_iff (dvd_refl p)).mpr hits)
  exact misses_1482 (List.mem_toFinset.mp ((exactPattern 1482 (by decide)).mp survives))

/-- For the 460-place Engelsma pattern, 113 is the exact first sieve cutoff.
For every allowed cutoff it occurs on an entire progression of all-composite
blocks, although 460 exceeds the 457 actual primes up to the block length. -/
theorem exact_cutoff (B : ℕ) :
    113 ≤ B ↔ ∃ x D : ℕ, 0<D ∧ ∀ t a : ℕ, a ≤ 3242 →
      (Rough B (x+t*D+a) ↔ a∈offsets.toFinset) ∧ ¬(x+t*D+a).Prime := by
  constructor
  · intro lower
    exact lift_pattern 3242 113 start admissible_460
      (fun a ha => in_window a (List.mem_toFinset.mp ha)) seed_460 B lower
  · rintro ⟨x,D,_,h⟩
    exact depth_necessary B x fun a ha => by simpa using (h 0 a ha).1

end RoughPatterns

namespace RoughAtlas
private def OnlyShift (p : ℕ) : Prop :=
  ∀ r : Fin p, r.val=start%p ∨ (offsets.any (fun a => (r.val+a)%p == 0))=true
private instance (p : ℕ) : Decidable (OnlyShift p) := by unfold OnlyShift; infer_instance
private theorem only_2 : OnlyShift 2 := by decide +kernel
private theorem only_3 : OnlyShift 3 := by decide +kernel
private theorem only_5 : OnlyShift 5 := by decide +kernel
private theorem only_7 : OnlyShift 7 := by decide +kernel
private theorem only_11 : OnlyShift 11 := by decide +kernel
private theorem only_13 : OnlyShift 13 := by decide +kernel
private theorem only_17 : OnlyShift 17 := by decide +kernel
private theorem only_19 : OnlyShift 19 := by decide +kernel
private theorem only_23 : OnlyShift 23 := by decide +kernel
private theorem only_29 : OnlyShift 29 := by decide +kernel
private theorem only_31 : OnlyShift 31 := by decide +kernel
private theorem only_37 : OnlyShift 37 := by decide +kernel
private theorem only_41 : OnlyShift 41 := by decide +kernel
private theorem only_43 : OnlyShift 43 := by decide +kernel
private theorem only_47 : OnlyShift 47 := by decide +kernel
private theorem only_53 : OnlyShift 53 := by decide +kernel
private theorem only_59 : OnlyShift 59 := by decide +kernel
private theorem only_61 : OnlyShift 61 := by decide +kernel
private theorem only_67 : OnlyShift 67 := by decide +kernel
private theorem only_71 : OnlyShift 71 := by decide +kernel
private theorem only_73 : OnlyShift 73 := by decide +kernel
private theorem only_79 : OnlyShift 79 := by decide +kernel
private theorem only_83 : OnlyShift 83 := by decide +kernel
private theorem only_89 : OnlyShift 89 := by decide +kernel
private theorem only_97 : OnlyShift 97 := by decide +kernel
private theorem only_101 : OnlyShift 101 := by decide +kernel
private theorem only_103 : OnlyShift 103 := by decide +kernel
private theorem only_107 : OnlyShift 107 := by decide +kernel
private theorem only_109 : OnlyShift 109 := by decide +kernel
private theorem only_113 : OnlyShift 113 := by decide +kernel

private theorem only_prime (p : ℕ) (hp : p.Prime) (bound : p≤113) : OnlyShift p := by
  have options : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 67 ∨ p = 71 ∨ p = 73 ∨ p = 79 ∨ p = 83 ∨ p = 89 ∨ p = 97 ∨ p = 101 ∨ p = 103 ∨ p = 107 ∨ p = 109 ∨ p = 113 := by
    have check : ∀ j : Fin 114, j.val.Prime → j.val = 2 ∨ j.val = 3 ∨ j.val = 5 ∨ j.val = 7 ∨ j.val = 11 ∨ j.val = 13 ∨ j.val = 17 ∨ j.val = 19 ∨ j.val = 23 ∨ j.val = 29 ∨ j.val = 31 ∨ j.val = 37 ∨ j.val = 41 ∨ j.val = 43 ∨ j.val = 47 ∨ j.val = 53 ∨ j.val = 59 ∨ j.val = 61 ∨ j.val = 67 ∨ j.val = 71 ∨ j.val = 73 ∨ j.val = 79 ∨ j.val = 83 ∨ j.val = 89 ∨ j.val = 97 ∨ j.val = 101 ∨ j.val = 103 ∨ j.val = 107 ∨ j.val = 109 ∨ j.val = 113 := by decide +kernel
    exact check ⟨p,by omega⟩ hp
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact only_2
  · exact only_3
  · exact only_5
  · exact only_7
  · exact only_11
  · exact only_13
  · exact only_17
  · exact only_19
  · exact only_23
  · exact only_29
  · exact only_31
  · exact only_37
  · exact only_41
  · exact only_43
  · exact only_47
  · exact only_53
  · exact only_59
  · exact only_61
  · exact only_67
  · exact only_71
  · exact only_73
  · exact only_79
  · exact only_83
  · exact only_89
  · exact only_97
  · exact only_101
  · exact only_103
  · exact only_107
  · exact only_109
  · exact only_113
theorem forced_shift (p x : ℕ) (hp : p.Prime) (bound : p≤113)
    (survive : ∀ a∈offsets, ¬ p ∣ x+a) : x ≡ start [MOD p] := by
  rcases only_prime p hp bound ⟨x%p,Nat.mod_lt _ hp.pos⟩ with eq | hit
  · exact eq
  · obtain ⟨a,ha,h⟩ := List.any_eq_true.mp hit
    have zero : (x%p+a)%p=0 := by simpa using h
    exact False.elim (survive a ha (((Nat.mod_modEq x p).add_right a).dvd_iff (dvd_refl p) |>.mp (Nat.dvd_of_mod_eq_zero zero)))
end RoughAtlas

namespace RoughPatterns

private theorem agree_on_product {x y : ℕ} (P : Finset ℕ)
    (prime : ∀ p∈P, Nat.Prime p) (agree : ∀ p∈P, x ≡ y [MOD p]) :
    x ≡ y [MOD ∏ p ∈ P, p] := by
  induction P using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (Nat.modEq_one : x ≡ y [MOD 1])
  | @insert p s fresh ih =>
    have pp := prime p (Finset.mem_insert_self p s)
    have ps (j : ℕ) (hj : j∈s) := prime j (Finset.mem_insert_of_mem hj)
    have co : p.Coprime (∏ j∈s,j) := Nat.coprime_prod_right_iff.mpr fun j hj =>
      (Nat.coprime_primes pp (ps j hj)).mpr (fun eq => fresh (eq ▸ hj))
    rw [Finset.prod_insert fresh,← Nat.modEq_and_modEq_iff_modEq_mul co]
    exact ⟨agree p (Finset.mem_insert_self p s), ih ps (fun j hj => agree j (Finset.mem_insert_of_mem hj))⟩

theorem agree_on_primorial (B x y : ℕ) :
    x ≡ y [MOD primorial B] ↔ ∀ p, p.Prime → p≤B → x ≡ y [MOD p] := by
  constructor
  · exact fun h p pp le => h.of_dvd (pp.dvd_primorial_iff.mpr le)
  · intro agree
    exact agree_on_product _ (fun _ hp => (Finset.mem_filter.mp hp).2) (fun p hp =>
      agree p (Finset.mem_filter.mp hp).2 (by have h := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; omega))

end RoughPatterns

namespace RoughPatterns
open RoughAtlas

/-- At every cutoff through 113, retaining all 460 offsets forces a single
translation class modulo the primorial, and that class suffices. -/
theorem only_translation (B x : ℕ) (small : B≤113) :
    (∀ a∈offsets.toFinset, Rough B (x+a)) ↔ x ≡ start [MOD primorial B] := by
  constructor
  · intro all
    exact (agree_on_primorial B x start).mpr fun p prime pB =>
      forced_shift p x prime (pB.trans small)
        (fun a ha => all a (List.mem_toFinset.mpr ha) p prime pB)
  · intro same a ha p prime pB hit
    have modp := (agree_on_primorial B x start).mp same p prime pB
    have inRange := in_window a (List.mem_toFinset.mp ha)
    have seed := (seed_460 a inRange).mpr ha
    exact seed p prime (pB.trans small) (((modp.add_right a).dvd_iff (dvd_refl p)).mp hit)

/-- In particular every translate retaining those offsets has exactly the same
sieve mask on every natural offset, even outside the original interval. -/
theorem forced_mask (B x : ℕ) (small : B≤113) (safe : ∀ a∈offsets.toFinset, Rough B (x+a))
    (j : ℕ) : Rough B (x+j) ↔ Rough B (start+j) := by
  have agree := (agree_on_primorial B x start).mp ((only_translation B x small).mp safe)
  constructor
  · intro h p prime pB hit
    exact h p prime pB ((((agree p prime pB).add_right j).dvd_iff (dvd_refl p)).mpr hit)
  · intro h p prime pB hit
    exact h p prime pB ((((agree p prime pB).add_right j).dvd_iff (dvd_refl p)).mp hit)

end RoughPatterns
