import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_1 : block 1 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_257 : block 257 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_513 : block 513 256 = 108 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_769 : block 769 256 = 107 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_1025 : block 1025 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_1281 : block 1281 256 = 104 := by decide +kernel

private theorem segment_257_512 : block 257 512 = 212 := by
  exact (block_split 257 256 256).trans (congrArg₂ (·+·) piece_257 piece_513)

private theorem segment_1_768 : block 1 768 = 315 := by
  exact (block_split 1 256 512).trans (congrArg₂ (·+·) piece_1 segment_257_512)

private theorem segment_1025_512 : block 1025 512 = 210 := by
  exact (block_split 1025 256 256).trans (congrArg₂ (·+·) piece_1025 piece_1281)

private theorem segment_769_768 : block 769 768 = 317 := by
  exact (block_split 769 256 512).trans (congrArg₂ (·+·) piece_769 segment_1025_512)

private theorem segment_1_1536 : block 1 1536 = 632 := by
  exact (block_split 1 768 768).trans (congrArg₂ (·+·) segment_1_768 segment_769_768)

theorem count_1 : block 1 1536 = 632 := segment_1_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_1
