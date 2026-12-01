import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_35329 : block 35329 256 = 101 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_35585 : block 35585 256 = 102 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_35841 : block 35841 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_36097 : block 36097 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_36353 : block 36353 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_36609 : block 36609 256 = 105 := by decide +kernel

private theorem segment_35585_512 : block 35585 512 = 207 := by
  exact (block_split 35585 256 256).trans (congrArg₂ (·+·) piece_35585 piece_35841)

private theorem segment_35329_768 : block 35329 768 = 308 := by
  exact (block_split 35329 256 512).trans (congrArg₂ (·+·) piece_35329 segment_35585_512)

private theorem segment_36353_512 : block 36353 512 = 210 := by
  exact (block_split 36353 256 256).trans (congrArg₂ (·+·) piece_36353 piece_36609)

private theorem segment_36097_768 : block 36097 768 = 316 := by
  exact (block_split 36097 256 512).trans (congrArg₂ (·+·) piece_36097 segment_36353_512)

private theorem segment_35329_1536 : block 35329 1536 = 624 := by
  exact (block_split 35329 768 768).trans (congrArg₂ (·+·) segment_35329_768 segment_36097_768)

theorem count_35329 : block 35329 1536 = 624 := segment_35329_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_35329
