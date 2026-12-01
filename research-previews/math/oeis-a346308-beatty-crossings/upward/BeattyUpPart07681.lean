import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_7681 : block 7681 256 = 100 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_7937 : block 7937 256 = 100 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_8193 : block 8193 256 = 101 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_8449 : block 8449 256 = 102 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_8705 : block 8705 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_8961 : block 8961 256 = 105 := by decide +kernel

private theorem segment_7937_512 : block 7937 512 = 201 := by
  exact (block_split 7937 256 256).trans (congrArg₂ (·+·) piece_7937 piece_8193)

private theorem segment_7681_768 : block 7681 768 = 301 := by
  exact (block_split 7681 256 512).trans (congrArg₂ (·+·) piece_7681 segment_7937_512)

private theorem segment_8705_512 : block 8705 512 = 210 := by
  exact (block_split 8705 256 256).trans (congrArg₂ (·+·) piece_8705 piece_8961)

private theorem segment_8449_768 : block 8449 768 = 312 := by
  exact (block_split 8449 256 512).trans (congrArg₂ (·+·) piece_8449 segment_8705_512)

private theorem segment_7681_1536 : block 7681 1536 = 613 := by
  exact (block_split 7681 768 768).trans (congrArg₂ (·+·) segment_7681_768 segment_8449_768)

theorem count_7681 : block 7681 1536 = 613 := segment_7681_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_7681
