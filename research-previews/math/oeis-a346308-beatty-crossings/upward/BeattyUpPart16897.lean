import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_16897 : block 16897 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_17153 : block 17153 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_17409 : block 17409 256 = 102 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_17665 : block 17665 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_17921 : block 17921 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_18177 : block 18177 256 = 105 := by decide +kernel

private theorem segment_17153_512 : block 17153 512 = 208 := by
  exact (block_split 17153 256 256).trans (congrArg₂ (·+·) piece_17153 piece_17409)

private theorem segment_16897_768 : block 16897 768 = 314 := by
  exact (block_split 16897 256 512).trans (congrArg₂ (·+·) piece_16897 segment_17153_512)

private theorem segment_17921_512 : block 17921 512 = 210 := by
  exact (block_split 17921 256 256).trans (congrArg₂ (·+·) piece_17921 piece_18177)

private theorem segment_17665_768 : block 17665 768 = 316 := by
  exact (block_split 17665 256 512).trans (congrArg₂ (·+·) piece_17665 segment_17921_512)

private theorem segment_16897_1536 : block 16897 1536 = 630 := by
  exact (block_split 16897 768 768).trans (congrArg₂ (·+·) segment_16897_768 segment_17665_768)

theorem count_16897 : block 16897 1536 = 630 := segment_16897_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_16897
