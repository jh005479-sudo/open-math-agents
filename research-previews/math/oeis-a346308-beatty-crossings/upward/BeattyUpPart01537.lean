import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_1537 : block 1537 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_1793 : block 1793 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_2049 : block 2049 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_2305 : block 2305 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_2561 : block 2561 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_2817 : block 2817 256 = 101 := by decide +kernel

private theorem segment_1793_512 : block 1793 512 = 208 := by
  exact (block_split 1793 256 256).trans (congrArg₂ (·+·) piece_1793 piece_2049)

private theorem segment_1537_768 : block 1537 768 = 312 := by
  exact (block_split 1537 256 512).trans (congrArg₂ (·+·) piece_1537 segment_1793_512)

private theorem segment_2561_512 : block 2561 512 = 204 := by
  exact (block_split 2561 256 256).trans (congrArg₂ (·+·) piece_2561 piece_2817)

private theorem segment_2305_768 : block 2305 768 = 308 := by
  exact (block_split 2305 256 512).trans (congrArg₂ (·+·) piece_2305 segment_2561_512)

private theorem segment_1537_1536 : block 1537 1536 = 620 := by
  exact (block_split 1537 768 768).trans (congrArg₂ (·+·) segment_1537_768 segment_2305_768)

theorem count_1537 : block 1537 1536 = 620 := segment_1537_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_1537
