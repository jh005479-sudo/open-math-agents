import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_26113 : block 26113 256 = 107 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_26369 : block 26369 256 = 109 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_26625 : block 26625 256 = 108 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_26881 : block 26881 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_27137 : block 27137 256 = 102 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_27393 : block 27393 256 = 104 := by decide +kernel

private theorem segment_26369_512 : block 26369 512 = 217 := by
  exact (block_split 26369 256 256).trans (congrArg₂ (·+·) piece_26369 piece_26625)

private theorem segment_26113_768 : block 26113 768 = 324 := by
  exact (block_split 26113 256 512).trans (congrArg₂ (·+·) piece_26113 segment_26369_512)

private theorem segment_27137_512 : block 27137 512 = 206 := by
  exact (block_split 27137 256 256).trans (congrArg₂ (·+·) piece_27137 piece_27393)

private theorem segment_26881_768 : block 26881 768 = 309 := by
  exact (block_split 26881 256 512).trans (congrArg₂ (·+·) piece_26881 segment_27137_512)

private theorem segment_26113_1536 : block 26113 1536 = 633 := by
  exact (block_split 26113 768 768).trans (congrArg₂ (·+·) segment_26113_768 segment_26881_768)

theorem count_26113 : block 26113 1536 = 633 := segment_26113_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_26113
