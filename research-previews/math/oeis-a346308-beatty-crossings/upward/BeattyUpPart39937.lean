import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_39937 : block 39937 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_40193 : block 40193 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_40449 : block 40449 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_40705 : block 40705 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_40961 : block 40961 256 = 102 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_41217 : block 41217 256 = 102 := by decide +kernel

private theorem segment_40193_512 : block 40193 512 = 206 := by
  exact (block_split 40193 256 256).trans (congrArg₂ (·+·) piece_40193 piece_40449)

private theorem segment_39937_768 : block 39937 768 = 309 := by
  exact (block_split 39937 256 512).trans (congrArg₂ (·+·) piece_39937 segment_40193_512)

private theorem segment_40961_512 : block 40961 512 = 204 := by
  exact (block_split 40961 256 256).trans (congrArg₂ (·+·) piece_40961 piece_41217)

private theorem segment_40705_768 : block 40705 768 = 307 := by
  exact (block_split 40705 256 512).trans (congrArg₂ (·+·) piece_40705 segment_40961_512)

private theorem segment_39937_1536 : block 39937 1536 = 616 := by
  exact (block_split 39937 768 768).trans (congrArg₂ (·+·) segment_39937_768 segment_40705_768)

theorem count_39937 : block 39937 1536 = 616 := segment_39937_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_39937
