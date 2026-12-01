import A057905Range00
import A057905Range01
import A057905Range02
import A057905Range03
import A057905Range04
import A057905Range05
import A057905Range06
import A057905Range07
import A057905Range08
import A057905Range09
import A057905Range10
import A057905Range11
import A057905Range12
import OMAReductions.R_oeis_a057905_R1

open A057905Ternary
namespace A057905Batch

theorem cover0To512 (i : ℕ) (lo : 0 ≤ i) (hi : i < 512) :
    ∃ g : ColorTable, ∀ x : Fin 6488, colorTest g (if i ≤ 378 then (i:ℤ) else (i:ℤ)+378) x.val=true := by
  by_cases cut : i < 256
  · exact cover0To256 i lo cut
  · exact cover256To512 i (by omega) hi

theorem cover512To1024 (i : ℕ) (lo : 512 ≤ i) (hi : i < 1024) :
    ∃ g : ColorTable, ∀ x : Fin 6488, colorTest g (if i ≤ 378 then (i:ℤ) else (i:ℤ)+378) x.val=true := by
  by_cases cut : i < 768
  · exact cover512To768 i lo cut
  · exact cover768To1024 i (by omega) hi

theorem cover1024To1536 (i : ℕ) (lo : 1024 ≤ i) (hi : i < 1536) :
    ∃ g : ColorTable, ∀ x : Fin 6488, colorTest g (if i ≤ 378 then (i:ℤ) else (i:ℤ)+378) x.val=true := by
  by_cases cut : i < 1280
  · exact cover1024To1280 i lo cut
  · exact cover1280To1536 i (by omega) hi

theorem cover1536To2048 (i : ℕ) (lo : 1536 ≤ i) (hi : i < 2048) :
    ∃ g : ColorTable, ∀ x : Fin 6488, colorTest g (if i ≤ 378 then (i:ℤ) else (i:ℤ)+378) x.val=true := by
  by_cases cut : i < 1792
  · exact cover1536To1792 i lo cut
  · exact cover1792To2048 i (by omega) hi

theorem cover2048To2560 (i : ℕ) (lo : 2048 ≤ i) (hi : i < 2560) :
    ∃ g : ColorTable, ∀ x : Fin 6488, colorTest g (if i ≤ 378 then (i:ℤ) else (i:ℤ)+378) x.val=true := by
  by_cases cut : i < 2304
  · exact cover2048To2304 i lo cut
  · exact cover2304To2560 i (by omega) hi

theorem cover2560To3072 (i : ℕ) (lo : 2560 ≤ i) (hi : i < 3072) :
    ∃ g : ColorTable, ∀ x : Fin 6488, colorTest g (if i ≤ 378 then (i:ℤ) else (i:ℤ)+378) x.val=true := by
  by_cases cut : i < 2816
  · exact cover2560To2816 i lo cut
  · exact cover2816To3072 i (by omega) hi

theorem cover0To1024 (i : ℕ) (lo : 0 ≤ i) (hi : i < 1024) :
    ∃ g : ColorTable, ∀ x : Fin 6488, colorTest g (if i ≤ 378 then (i:ℤ) else (i:ℤ)+378) x.val=true := by
  by_cases cut : i < 512
  · exact cover0To512 i lo cut
  · exact cover512To1024 i (by omega) hi

theorem cover1024To2048 (i : ℕ) (lo : 1024 ≤ i) (hi : i < 2048) :
    ∃ g : ColorTable, ∀ x : Fin 6488, colorTest g (if i ≤ 378 then (i:ℤ) else (i:ℤ)+378) x.val=true := by
  by_cases cut : i < 1536
  · exact cover1024To1536 i lo cut
  · exact cover1536To2048 i (by omega) hi

theorem cover2048To3072 (i : ℕ) (lo : 2048 ≤ i) (hi : i < 3072) :
    ∃ g : ColorTable, ∀ x : Fin 6488, colorTest g (if i ≤ 378 then (i:ℤ) else (i:ℤ)+378) x.val=true := by
  by_cases cut : i < 2560
  · exact cover2048To2560 i lo cut
  · exact cover2560To3072 i (by omega) hi

theorem cover0To2048 (i : ℕ) (lo : 0 ≤ i) (hi : i < 2048) :
    ∃ g : ColorTable, ∀ x : Fin 6488, colorTest g (if i ≤ 378 then (i:ℤ) else (i:ℤ)+378) x.val=true := by
  by_cases cut : i < 1024
  · exact cover0To1024 i lo cut
  · exact cover1024To2048 i (by omega) hi

theorem cover2048To3281 (i : ℕ) (lo : 2048 ≤ i) (hi : i < 3281) :
    ∃ g : ColorTable, ∀ x : Fin 6488, colorTest g (if i ≤ 378 then (i:ℤ) else (i:ℤ)+378) x.val=true := by
  by_cases cut : i < 3072
  · exact cover2048To3072 i lo cut
  · exact cover3072To3281 i (by omega) hi

theorem cover0To3281 (i : ℕ) (lo : 0 ≤ i) (hi : i < 3281) :
    ∃ g : ColorTable, ∀ x : Fin 6488, colorTest g (if i ≤ 378 then (i:ℤ) else (i:ℤ)+378) x.val=true := by
  by_cases cut : i < 2048
  · exact cover0To2048 i lo cut
  · exact cover2048To3281 i (by omega) hi

theorem all_classes (r : Fin 6561) (chosen : representative r.val) :
    ∃ g : ColorTable, ∀ x : Fin 6488, colorTest g r.val x.val=true := by
  rcases chosen with h|⟨lo,hi⟩
  · have small := cover0To3281 r.val (Nat.zero_le _) (by omega)
    simpa only [if_pos h] using small
  · have k : 378<r.val-378 := by omega
    have val := cover0To3281 (r.val-378) (Nat.zero_le _) (by omega)
    rw [if_neg (by omega)] at val
    have e : ((r.val-378 : ℕ):ℤ)+378=(r.val:ℤ) := by omega
    rwa [e] at val

theorem endpoint_not_four_cubes :
    ¬ ∃ a b c d : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a^3+b^3+c^3+d^3=endpoint := no_endpoint_of_colors all_classes

theorem main : OMA.R_oeis_a057905_R1.H1 :=
  ⟨by decide, endpoint_not_four_cubes⟩

end A057905Batch
#print axioms A057905Batch.main
