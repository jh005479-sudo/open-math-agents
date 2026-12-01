import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_18433 : block 18433 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_18689 : block 18689 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_18945 : block 18945 256 = 99 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_19201 : block 19201 256 = 101 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_19457 : block 19457 256 = 102 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_19713 : block 19713 256 = 106 := by decide +kernel

private theorem segment_18689_512 : block 18689 512 = 202 := by
  exact (block_split 18689 256 256).trans (congrArg₂ (·+·) piece_18689 piece_18945)

private theorem segment_18433_768 : block 18433 768 = 308 := by
  exact (block_split 18433 256 512).trans (congrArg₂ (·+·) piece_18433 segment_18689_512)

private theorem segment_19457_512 : block 19457 512 = 208 := by
  exact (block_split 19457 256 256).trans (congrArg₂ (·+·) piece_19457 piece_19713)

private theorem segment_19201_768 : block 19201 768 = 309 := by
  exact (block_split 19201 256 512).trans (congrArg₂ (·+·) piece_19201 segment_19457_512)

private theorem segment_18433_1536 : block 18433 1536 = 617 := by
  exact (block_split 18433 768 768).trans (congrArg₂ (·+·) segment_18433_768 segment_19201_768)

theorem count_18433 : block 18433 1536 = 617 := segment_18433_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_18433
