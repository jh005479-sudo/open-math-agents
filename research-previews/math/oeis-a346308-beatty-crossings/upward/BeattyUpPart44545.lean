import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_44545 : block 44545 256 = 102 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_44801 : block 44801 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_45057 : block 45057 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_45313 : block 45313 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_45569 : block 45569 256 = 107 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_45825 : block 45825 256 = 104 := by decide +kernel

private theorem segment_44801_512 : block 44801 512 = 207 := by
  exact (block_split 44801 256 256).trans (congrArg₂ (·+·) piece_44801 piece_45057)

private theorem segment_44545_768 : block 44545 768 = 309 := by
  exact (block_split 44545 256 512).trans (congrArg₂ (·+·) piece_44545 segment_44801_512)

private theorem segment_45569_512 : block 45569 512 = 211 := by
  exact (block_split 45569 256 256).trans (congrArg₂ (·+·) piece_45569 piece_45825)

private theorem segment_45313_768 : block 45313 768 = 317 := by
  exact (block_split 45313 256 512).trans (congrArg₂ (·+·) piece_45313 segment_45569_512)

private theorem segment_44545_1536 : block 44545 1536 = 626 := by
  exact (block_split 44545 768 768).trans (congrArg₂ (·+·) segment_44545_768 segment_45313_768)

theorem count_44545 : block 44545 1536 = 626 := segment_44545_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_44545
