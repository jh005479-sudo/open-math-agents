import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_41473 : block 41473 256 = 102 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_41729 : block 41729 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_41985 : block 41985 256 = 107 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_42241 : block 42241 256 = 109 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_42497 : block 42497 256 = 108 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_42753 : block 42753 256 = 108 := by decide +kernel

private theorem segment_41729_512 : block 41729 512 = 210 := by
  exact (block_split 41729 256 256).trans (congrArg₂ (·+·) piece_41729 piece_41985)

private theorem segment_41473_768 : block 41473 768 = 312 := by
  exact (block_split 41473 256 512).trans (congrArg₂ (·+·) piece_41473 segment_41729_512)

private theorem segment_42497_512 : block 42497 512 = 216 := by
  exact (block_split 42497 256 256).trans (congrArg₂ (·+·) piece_42497 piece_42753)

private theorem segment_42241_768 : block 42241 768 = 325 := by
  exact (block_split 42241 256 512).trans (congrArg₂ (·+·) piece_42241 segment_42497_512)

private theorem segment_41473_1536 : block 41473 1536 = 637 := by
  exact (block_split 41473 768 768).trans (congrArg₂ (·+·) segment_41473_768 segment_42241_768)

theorem count_41473 : block 41473 1536 = 637 := segment_41473_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_41473
