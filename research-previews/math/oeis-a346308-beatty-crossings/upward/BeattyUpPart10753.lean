import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_10753 : block 10753 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_11009 : block 11009 256 = 102 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_11265 : block 11265 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_11521 : block 11521 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_11777 : block 11777 256 = 107 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_12033 : block 12033 256 = 107 := by decide +kernel

private theorem segment_11009_512 : block 11009 512 = 205 := by
  exact (block_split 11009 256 256).trans (congrArg₂ (·+·) piece_11009 piece_11265)

private theorem segment_10753_768 : block 10753 768 = 308 := by
  exact (block_split 10753 256 512).trans (congrArg₂ (·+·) piece_10753 segment_11009_512)

private theorem segment_11777_512 : block 11777 512 = 214 := by
  exact (block_split 11777 256 256).trans (congrArg₂ (·+·) piece_11777 piece_12033)

private theorem segment_11521_768 : block 11521 768 = 319 := by
  exact (block_split 11521 256 512).trans (congrArg₂ (·+·) piece_11521 segment_11777_512)

private theorem segment_10753_1536 : block 10753 1536 = 627 := by
  exact (block_split 10753 768 768).trans (congrArg₂ (·+·) segment_10753_768 segment_11521_768)

theorem count_10753 : block 10753 1536 = 627 := segment_10753_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_10753
