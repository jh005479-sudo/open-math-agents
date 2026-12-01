import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_27649 : block 27649 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_27905 : block 27905 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_28161 : block 28161 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_28417 : block 28417 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_28673 : block 28673 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_28929 : block 28929 256 = 104 := by decide +kernel

private theorem segment_27905_512 : block 27905 512 = 211 := by
  exact (block_split 27905 256 256).trans (congrArg₂ (·+·) piece_27905 piece_28161)

private theorem segment_27649_768 : block 27649 768 = 315 := by
  exact (block_split 27649 256 512).trans (congrArg₂ (·+·) piece_27649 segment_27905_512)

private theorem segment_28673_512 : block 28673 512 = 208 := by
  exact (block_split 28673 256 256).trans (congrArg₂ (·+·) piece_28673 piece_28929)

private theorem segment_28417_768 : block 28417 768 = 312 := by
  exact (block_split 28417 256 512).trans (congrArg₂ (·+·) piece_28417 segment_28673_512)

private theorem segment_27649_1536 : block 27649 1536 = 627 := by
  exact (block_split 27649 768 768).trans (congrArg₂ (·+·) segment_27649_768 segment_28417_768)

theorem count_27649 : block 27649 1536 = 627 := segment_27649_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_27649
