import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_13825 : block 13825 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_14081 : block 14081 256 = 102 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_14337 : block 14337 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_14593 : block 14593 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_14849 : block 14849 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_15105 : block 15105 256 = 110 := by decide +kernel

private theorem segment_14081_512 : block 14081 512 = 206 := by
  exact (block_split 14081 256 256).trans (congrArg₂ (·+·) piece_14081 piece_14337)

private theorem segment_13825_768 : block 13825 768 = 309 := by
  exact (block_split 13825 256 512).trans (congrArg₂ (·+·) piece_13825 segment_14081_512)

private theorem segment_14849_512 : block 14849 512 = 216 := by
  exact (block_split 14849 256 256).trans (congrArg₂ (·+·) piece_14849 piece_15105)

private theorem segment_14593_768 : block 14593 768 = 320 := by
  exact (block_split 14593 256 512).trans (congrArg₂ (·+·) piece_14593 segment_14849_512)

private theorem segment_13825_1536 : block 13825 1536 = 629 := by
  exact (block_split 13825 768 768).trans (congrArg₂ (·+·) segment_13825_768 segment_14593_768)

theorem count_13825 : block 13825 1536 = 629 := segment_13825_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_13825
