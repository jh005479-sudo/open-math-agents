import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_36865 : block 36865 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_37121 : block 37121 256 = 107 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_37377 : block 37377 256 = 108 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_37633 : block 37633 256 = 108 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_37889 : block 37889 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_38145 : block 38145 256 = 102 := by decide +kernel

private theorem segment_37121_512 : block 37121 512 = 215 := by
  exact (block_split 37121 256 256).trans (congrArg₂ (·+·) piece_37121 piece_37377)

private theorem segment_36865_768 : block 36865 768 = 319 := by
  exact (block_split 36865 256 512).trans (congrArg₂ (·+·) piece_36865 segment_37121_512)

private theorem segment_37889_512 : block 37889 512 = 207 := by
  exact (block_split 37889 256 256).trans (congrArg₂ (·+·) piece_37889 piece_38145)

private theorem segment_37633_768 : block 37633 768 = 315 := by
  exact (block_split 37633 256 512).trans (congrArg₂ (·+·) piece_37633 segment_37889_512)

private theorem segment_36865_1536 : block 36865 1536 = 634 := by
  exact (block_split 36865 768 768).trans (congrArg₂ (·+·) segment_36865_768 segment_37633_768)

theorem count_36865 : block 36865 1536 = 634 := segment_36865_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_36865
