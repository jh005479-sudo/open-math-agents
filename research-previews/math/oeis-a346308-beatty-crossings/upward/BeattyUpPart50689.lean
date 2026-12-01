import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_50689 : block 50689 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_50945 : block 50945 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_51201 : block 51201 256 = 101 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_51457 : block 51457 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_51713 : block 51713 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_51969 : block 51969 72 = 28 := by decide +kernel

private theorem segment_50945_512 : block 50945 512 = 204 := by
  exact (block_split 50945 256 256).trans (congrArg₂ (·+·) piece_50945 piece_51201)

private theorem segment_50689_768 : block 50689 768 = 309 := by
  exact (block_split 50689 256 512).trans (congrArg₂ (·+·) piece_50689 segment_50945_512)

private theorem segment_51713_328 : block 51713 328 = 132 := by
  exact (block_split 51713 256 72).trans (congrArg₂ (·+·) piece_51713 piece_51969)

private theorem segment_51457_584 : block 51457 584 = 235 := by
  exact (block_split 51457 256 328).trans (congrArg₂ (·+·) piece_51457 segment_51713_328)

private theorem segment_50689_1352 : block 50689 1352 = 544 := by
  exact (block_split 50689 768 584).trans (congrArg₂ (·+·) segment_50689_768 segment_51457_584)

theorem count_50689 : block 50689 1352 = 544 := segment_50689_1352
end BeattySharpUpward
#print axioms BeattySharpUpward.count_50689
