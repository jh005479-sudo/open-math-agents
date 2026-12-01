import Mathlib

namespace BeattyBands

theorem six_site_intersection (s t : Finset (Fin 6)) (hs : 4 ≤ s.card) (ht : 3 ≤ t.card) :
    (s ∩ t).Nonempty := by
  have count := Finset.card_union_add_card_inter s t
  have bound : (s ∪ t).card ≤ 6 := by simpa using Finset.card_le_univ (s ∪ t)
  apply Finset.card_pos.mp
  omega

theorem six_steps (x : ℝ) :
    ⌊x⌋ + 4 ≤ ⌊x+6/Real.sqrt 2⌋ ∧ ⌊x⌋ + 3 ≤ ⌊x+6/Real.sqrt 3⌋ := by
  have a : Real.sqrt 2 ≤ (3/2:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have b : Real.sqrt 3 ≤ (2:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h2 : (4:ℝ) ≤ 6/Real.sqrt 2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have h3 : (3:ℝ) ≤ 6/Real.sqrt 3 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  constructor
  · calc
      ⌊x⌋ + 4 = ⌊x+(4:ℤ)⌋ := (Int.floor_add_intCast x 4).symm
      _ ≤ _ := Int.floor_mono (by push_cast; linarith)
  · calc
      ⌊x⌋ + 3 = ⌊x+(3:ℤ)⌋ := (Int.floor_add_intCast x 3).symm
      _ ≤ _ := Int.floor_mono (by push_cast; linarith)

theorem index_band (n : ℕ) (a k H g : ℝ) (hg : 0<g)
    (inside : |a-⌊(n:ℝ)/g⌋-k| ≤ H) :
    |(n:ℝ)-g*(a+1)+g*k| ≤ g*(H+1) := by
  have low := Int.floor_le ((n:ℝ)/g)
  have high := Int.lt_floor_add_one ((n:ℝ)/g)
  have le := (le_div_iff₀ hg).mp low
  have lt := (div_lt_iff₀ hg).mp high
  obtain ⟨hl,hu⟩ := abs_le.mp inside
  apply abs_le.mpr
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hu hg.le,le]
  · nlinarith only [mul_le_mul_of_nonneg_left hl hg.le,lt,hg.le]

theorem window_bound (e : ℕ → ℕ) (step : ∀ n, e (n+1) ≤ e n+6) (u j : ℕ) :
    e (u+j) ≤ e u+6*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj := step (u+j)
    simpa only [Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one,Nat.add_assoc] using (show e (u+j+1) ≤ e u+(6*j+6) by omega)

theorem transfer_uniform (e : ℕ → ℕ) (inc : StrictMono e) (gap : ∀ n, e (n+1) ≤ e n+6)
    (d s : ℕ → ℝ) (center : ℝ → ℝ) (H R : ℝ)
    (matchBand : ∀ (n : ℕ) (k : ℝ), |d n - k| ≤ H → |s (e n) - center k| ≤ R)
    (physical : ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ L ≥ N, ∀ (u : ℕ) (c : ℝ),
      (((Finset.Ico u (u+L)).filter (fun t => |s t-c| ≤ R)).card:ℝ) ≤ ε*L) :
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ L ≥ N, ∀ (u : ℕ) (k : ℝ),
      (((Finset.Ico u (u+L)).filter (fun n => |d n-(k:ℝ)| ≤ H)).card:ℝ) ≤ ε*L := by
  intro ε hε
  obtain ⟨N,hN⟩ := physical (ε/6) (by positivity)
  refine ⟨N,?_⟩
  intro L hL u k
  let X := (Finset.Ico u (u+L)).filter (fun n => |d n-(k:ℝ)| ≤ H)
  let Y := (Finset.Ico (e u) (e u+6*L)).filter (fun t => |s t-center k| ≤ R)
  have sub : X.image e ⊆ Y := by
    intro t ht
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hm,band⟩ := Finset.mem_filter.mp hn
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hm
    have last := window_bound e gap u (n-u)
    rw [Nat.add_sub_of_le lo] at last
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨inc.monotone lo,by omega⟩,matchBand n k band⟩
  have card : X.card ≤ Y.card := by
    rw [←Finset.card_image_of_injective X inc.injective]
    exact Finset.card_le_card sub
  have b := hN (6*L) (by omega) (e u) (center k)
  change (X.card:ℝ) ≤ ε*L
  calc
    _ ≤ (Y.card:ℝ) := by exact_mod_cast card
    _ ≤ (ε/6)*(6*L:ℕ) := b
    _ = _ := by push_cast; ring

end BeattyBands
