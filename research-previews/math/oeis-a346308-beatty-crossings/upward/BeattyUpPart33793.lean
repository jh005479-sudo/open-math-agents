import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_33793 : block 33793 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_34049 : block 34049 256 = 107 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_34305 : block 34305 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_34561 : block 34561 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_34817 : block 34817 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_35073 : block 35073 256 = 101 := by decide +kernel

private theorem segment_34049_512 : block 34049 512 = 213 := by
  exact (block_split 34049 256 256).trans (congrArg₂ (·+·) piece_34049 piece_34305)

private theorem segment_33793_768 : block 33793 768 = 317 := by
  exact (block_split 33793 256 512).trans (congrArg₂ (·+·) piece_33793 segment_34049_512)

private theorem segment_34817_512 : block 34817 512 = 204 := by
  exact (block_split 34817 256 256).trans (congrArg₂ (·+·) piece_34817 piece_35073)

private theorem segment_34561_768 : block 34561 768 = 310 := by
  exact (block_split 34561 256 512).trans (congrArg₂ (·+·) piece_34561 segment_34817_512)

private theorem segment_33793_1536 : block 33793 1536 = 627 := by
  exact (block_split 33793 768 768).trans (congrArg₂ (·+·) segment_33793_768 segment_34561_768)

theorem count_33793 : block 33793 1536 = 627 := segment_33793_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_33793
