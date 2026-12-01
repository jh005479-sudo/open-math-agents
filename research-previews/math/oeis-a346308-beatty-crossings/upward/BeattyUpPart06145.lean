import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_6145 : block 6145 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_6401 : block 6401 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_6657 : block 6657 256 = 107 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_6913 : block 6913 256 = 107 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_7169 : block 7169 256 = 108 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_7425 : block 7425 256 = 103 := by decide +kernel

private theorem segment_6401_512 : block 6401 512 = 212 := by
  exact (block_split 6401 256 256).trans (congrArg₂ (·+·) piece_6401 piece_6657)

private theorem segment_6145_768 : block 6145 768 = 315 := by
  exact (block_split 6145 256 512).trans (congrArg₂ (·+·) piece_6145 segment_6401_512)

private theorem segment_7169_512 : block 7169 512 = 211 := by
  exact (block_split 7169 256 256).trans (congrArg₂ (·+·) piece_7169 piece_7425)

private theorem segment_6913_768 : block 6913 768 = 318 := by
  exact (block_split 6913 256 512).trans (congrArg₂ (·+·) piece_6913 segment_7169_512)

private theorem segment_6145_1536 : block 6145 1536 = 633 := by
  exact (block_split 6145 768 768).trans (congrArg₂ (·+·) segment_6145_768 segment_6913_768)

theorem count_6145 : block 6145 1536 = 633 := segment_6145_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_6145
