import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_4609 : block 4609 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_4865 : block 4865 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_5121 : block 5121 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_5377 : block 5377 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_5633 : block 5633 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_5889 : block 5889 256 = 106 := by decide +kernel

private theorem segment_4865_512 : block 4865 512 = 210 := by
  exact (block_split 4865 256 256).trans (congrArg₂ (·+·) piece_4865 piece_5121)

private theorem segment_4609_768 : block 4609 768 = 314 := by
  exact (block_split 4609 256 512).trans (congrArg₂ (·+·) piece_4609 segment_4865_512)

private theorem segment_5633_512 : block 5633 512 = 212 := by
  exact (block_split 5633 256 256).trans (congrArg₂ (·+·) piece_5633 piece_5889)

private theorem segment_5377_768 : block 5377 768 = 318 := by
  exact (block_split 5377 256 512).trans (congrArg₂ (·+·) piece_5377 segment_5633_512)

private theorem segment_4609_1536 : block 4609 1536 = 632 := by
  exact (block_split 4609 768 768).trans (congrArg₂ (·+·) segment_4609_768 segment_5377_768)

theorem count_4609 : block 4609 1536 = 632 := segment_4609_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_4609
