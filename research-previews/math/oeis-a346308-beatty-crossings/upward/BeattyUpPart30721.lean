import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_30721 : block 30721 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_30977 : block 30977 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_31233 : block 31233 256 = 109 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_31489 : block 31489 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_31745 : block 31745 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_32001 : block 32001 256 = 104 := by decide +kernel

private theorem segment_30977_512 : block 30977 512 = 215 := by
  exact (block_split 30977 256 256).trans (congrArg₂ (·+·) piece_30977 piece_31233)

private theorem segment_30721_768 : block 30721 768 = 320 := by
  exact (block_split 30721 256 512).trans (congrArg₂ (·+·) piece_30721 segment_30977_512)

private theorem segment_31745_512 : block 31745 512 = 210 := by
  exact (block_split 31745 256 256).trans (congrArg₂ (·+·) piece_31745 piece_32001)

private theorem segment_31489_768 : block 31489 768 = 316 := by
  exact (block_split 31489 256 512).trans (congrArg₂ (·+·) piece_31489 segment_31745_512)

private theorem segment_30721_1536 : block 30721 1536 = 636 := by
  exact (block_split 30721 768 768).trans (congrArg₂ (·+·) segment_30721_768 segment_31489_768)

theorem count_30721 : block 30721 1536 = 636 := segment_30721_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_30721
