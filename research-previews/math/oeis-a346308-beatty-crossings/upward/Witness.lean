import BeattyUpPart00001
import BeattyUpPart01537
import BeattyUpPart03073
import BeattyUpPart04609
import BeattyUpPart06145
import BeattyUpPart07681
import BeattyUpPart09217
import BeattyUpPart10753
import BeattyUpPart12289
import BeattyUpPart13825
import BeattyUpPart15361
import BeattyUpPart16897
import BeattyUpPart18433
import BeattyUpPart19969
import BeattyUpPart21505
import BeattyUpPart23041
import BeattyUpPart24577
import BeattyUpPart26113
import BeattyUpPart27649
import BeattyUpPart29185
import BeattyUpPart30721
import BeattyUpPart32257
import BeattyUpPart33793
import BeattyUpPart35329
import BeattyUpPart36865
import BeattyUpPart38401
import BeattyUpPart39937
import BeattyUpPart41473
import BeattyUpPart43009
import BeattyUpPart44545
import BeattyUpPart46081
import BeattyUpPart47617
import BeattyUpPart49153
import BeattyUpPart50689
namespace BeattySharpUpward
theorem merge_verified (s n m x y : ℕ) (h : block s n = x) (k : block (s+n) m = y) :
    block s (n+m) = x+y := (block_split s n m).trans (congrArg₂ Nat.add h k)

private theorem segment_1_3072 : block 1 3072 = 1252 :=
  merge_verified 1 1536 1536 632 620 count_1 count_1537

private theorem segment_3073_3072 : block 3073 3072 = 1262 :=
  merge_verified 3073 1536 1536 630 632 count_3073 count_4609

private theorem segment_1_6144 : block 1 6144 = 2514 :=
  merge_verified 1 3072 3072 1252 1262 segment_1_3072 segment_3073_3072

private theorem segment_6145_3072 : block 6145 3072 = 1246 :=
  merge_verified 6145 1536 1536 633 613 count_6145 count_7681

private theorem segment_9217_3072 : block 9217 3072 = 1266 :=
  merge_verified 9217 1536 1536 639 627 count_9217 count_10753

private theorem segment_6145_6144 : block 6145 6144 = 2512 :=
  merge_verified 6145 3072 3072 1246 1266 segment_6145_3072 segment_9217_3072

private theorem segment_1_12288 : block 1 12288 = 5026 :=
  merge_verified 1 6144 6144 2514 2512 segment_1_6144 segment_6145_6144

private theorem segment_12289_3072 : block 12289 3072 = 1250 :=
  merge_verified 12289 1536 1536 621 629 count_12289 count_13825

private theorem segment_15361_3072 : block 15361 3072 = 1257 :=
  merge_verified 15361 1536 1536 627 630 count_15361 count_16897

private theorem segment_12289_6144 : block 12289 6144 = 2507 :=
  merge_verified 12289 3072 3072 1250 1257 segment_12289_3072 segment_15361_3072

private theorem segment_18433_3072 : block 18433 3072 = 1251 :=
  merge_verified 18433 1536 1536 617 634 count_18433 count_19969

private theorem segment_23041_3072 : block 23041 3072 = 1249 :=
  merge_verified 23041 1536 1536 624 625 count_23041 count_24577

private theorem segment_21505_4608 : block 21505 4608 = 1877 :=
  merge_verified 21505 1536 3072 628 1249 count_21505 segment_23041_3072

private theorem segment_18433_7680 : block 18433 7680 = 3128 :=
  merge_verified 18433 3072 4608 1251 1877 segment_18433_3072 segment_21505_4608

private theorem segment_12289_13824 : block 12289 13824 = 5635 :=
  merge_verified 12289 6144 7680 2507 3128 segment_12289_6144 segment_18433_7680

private theorem segment_1_26112 : block 1 26112 = 10661 :=
  merge_verified 1 12288 13824 5026 5635 segment_1_12288 segment_12289_13824

private theorem segment_26113_3072 : block 26113 3072 = 1260 :=
  merge_verified 26113 1536 1536 633 627 count_26113 count_27649

private theorem segment_29185_3072 : block 29185 3072 = 1254 :=
  merge_verified 29185 1536 1536 618 636 count_29185 count_30721

private theorem segment_26113_6144 : block 26113 6144 = 2514 :=
  merge_verified 26113 3072 3072 1260 1254 segment_26113_3072 segment_29185_3072

private theorem segment_32257_3072 : block 32257 3072 = 1252 :=
  merge_verified 32257 1536 1536 625 627 count_32257 count_33793

private theorem segment_35329_3072 : block 35329 3072 = 1258 :=
  merge_verified 35329 1536 1536 624 634 count_35329 count_36865

private theorem segment_32257_6144 : block 32257 6144 = 2510 :=
  merge_verified 32257 3072 3072 1252 1258 segment_32257_3072 segment_35329_3072

private theorem segment_26113_12288 : block 26113 12288 = 5024 :=
  merge_verified 26113 6144 6144 2514 2510 segment_26113_6144 segment_32257_6144

private theorem segment_38401_3072 : block 38401 3072 = 1246 :=
  merge_verified 38401 1536 1536 630 616 count_38401 count_39937

private theorem segment_41473_3072 : block 41473 3072 = 1262 :=
  merge_verified 41473 1536 1536 637 625 count_41473 count_43009

private theorem segment_38401_6144 : block 38401 6144 = 2508 :=
  merge_verified 38401 3072 3072 1246 1262 segment_38401_3072 segment_41473_3072

private theorem segment_44545_3072 : block 44545 3072 = 1247 :=
  merge_verified 44545 1536 1536 626 621 count_44545 count_46081

private theorem segment_49153_2888 : block 49153 2888 = 1168 :=
  merge_verified 49153 1536 1352 624 544 count_49153 count_50689

private theorem segment_47617_4424 : block 47617 4424 = 1804 :=
  merge_verified 47617 1536 2888 636 1168 count_47617 segment_49153_2888

private theorem segment_44545_7496 : block 44545 7496 = 3051 :=
  merge_verified 44545 3072 4424 1247 1804 segment_44545_3072 segment_47617_4424

private theorem segment_38401_13640 : block 38401 13640 = 5559 :=
  merge_verified 38401 6144 7496 2508 3051 segment_38401_6144 segment_44545_7496

private theorem segment_26113_25928 : block 26113 25928 = 10583 :=
  merge_verified 26113 12288 13640 5024 5559 segment_26113_12288 segment_38401_13640

private theorem segment_1_52040 : block 1 52040 = 21244 :=
  merge_verified 1 26112 25928 10661 10583 segment_1_26112 segment_26113_25928

theorem count_through_52040 : block 1 52040 = 21244 := segment_1_52040

/-- Starting from the actual common-event rank at site 52040, the only return
to level two in the full 225-site window is its leftmost site. -/
theorem level_two_witness :
    scan 2 52041 225 (block 1 52040) = [52041] ∧
    block 1 52153 = 21291 ∧
    ((List.range' 52153 5).filter commonHit) = [52153,52157] ∧
    Nat.sqrt (6*21291^2) = 52152 ∧ Nat.sqrt (6*21292^2) = 52154 := by
  have same := congrArg (scan 2 52041 225) count_through_52040
  refine ⟨same.trans local_observations.1, ?_, local_observations.2.2⟩
  exact merge_verified 1 52040 113 21244 47 count_through_52040 local_observations.2.1
end BeattySharpUpward
#print axioms BeattySharpUpward.level_two_witness
