import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_23041 : block 23041 256 = 108 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_23297 : block 23297 256 = 109 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_23553 : block 23553 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_23809 : block 23809 256 = 101 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_24065 : block 24065 256 = 100 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_24321 : block 24321 256 = 103 := by decide +kernel

private theorem segment_23297_512 : block 23297 512 = 212 := by
  exact (block_split 23297 256 256).trans (congrArg₂ (·+·) piece_23297 piece_23553)

private theorem segment_23041_768 : block 23041 768 = 320 := by
  exact (block_split 23041 256 512).trans (congrArg₂ (·+·) piece_23041 segment_23297_512)

private theorem segment_24065_512 : block 24065 512 = 203 := by
  exact (block_split 24065 256 256).trans (congrArg₂ (·+·) piece_24065 piece_24321)

private theorem segment_23809_768 : block 23809 768 = 304 := by
  exact (block_split 23809 256 512).trans (congrArg₂ (·+·) piece_23809 segment_24065_512)

private theorem segment_23041_1536 : block 23041 1536 = 624 := by
  exact (block_split 23041 768 768).trans (congrArg₂ (·+·) segment_23041_768 segment_23809_768)

theorem count_23041 : block 23041 1536 = 624 := segment_23041_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_23041
