import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_19969 : block 19969 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_20225 : block 20225 256 = 107 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_20481 : block 20481 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_20737 : block 20737 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_20993 : block 20993 256 = 107 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_21249 : block 21249 256 = 105 := by decide +kernel

private theorem segment_20225_512 : block 20225 512 = 213 := by
  exact (block_split 20225 256 256).trans (congrArg₂ (·+·) piece_20225 piece_20481)

private theorem segment_19969_768 : block 19969 768 = 319 := by
  exact (block_split 19969 256 512).trans (congrArg₂ (·+·) piece_19969 segment_20225_512)

private theorem segment_20993_512 : block 20993 512 = 212 := by
  exact (block_split 20993 256 256).trans (congrArg₂ (·+·) piece_20993 piece_21249)

private theorem segment_20737_768 : block 20737 768 = 315 := by
  exact (block_split 20737 256 512).trans (congrArg₂ (·+·) piece_20737 segment_20993_512)

private theorem segment_19969_1536 : block 19969 1536 = 634 := by
  exact (block_split 19969 768 768).trans (congrArg₂ (·+·) segment_19969_768 segment_20737_768)

theorem count_19969 : block 19969 1536 = 634 := segment_19969_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_19969
