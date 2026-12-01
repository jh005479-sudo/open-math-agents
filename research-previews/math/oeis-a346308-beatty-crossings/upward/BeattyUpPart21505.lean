import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_21505 : block 21505 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_21761 : block 21761 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_22017 : block 22017 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_22273 : block 22273 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_22529 : block 22529 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_22785 : block 22785 256 = 106 := by decide +kernel

private theorem segment_21761_512 : block 21761 512 = 211 := by
  exact (block_split 21761 256 256).trans (congrArg₂ (·+·) piece_21761 piece_22017)

private theorem segment_21505_768 : block 21505 768 = 316 := by
  exact (block_split 21505 256 512).trans (congrArg₂ (·+·) piece_21505 segment_21761_512)

private theorem segment_22529_512 : block 22529 512 = 209 := by
  exact (block_split 22529 256 256).trans (congrArg₂ (·+·) piece_22529 piece_22785)

private theorem segment_22273_768 : block 22273 768 = 312 := by
  exact (block_split 22273 256 512).trans (congrArg₂ (·+·) piece_22273 segment_22529_512)

private theorem segment_21505_1536 : block 21505 1536 = 628 := by
  exact (block_split 21505 768 768).trans (congrArg₂ (·+·) segment_21505_768 segment_22273_768)

theorem count_21505 : block 21505 1536 = 628 := segment_21505_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_21505
