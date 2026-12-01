import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_12289 : block 12289 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_12545 : block 12545 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_12801 : block 12801 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_13057 : block 13057 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_13313 : block 13313 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_13569 : block 13569 256 = 102 := by decide +kernel

private theorem segment_12545_512 : block 12545 512 = 209 := by
  exact (block_split 12545 256 256).trans (congrArg₂ (·+·) piece_12545 piece_12801)

private theorem segment_12289_768 : block 12289 768 = 312 := by
  exact (block_split 12289 256 512).trans (congrArg₂ (·+·) piece_12289 segment_12545_512)

private theorem segment_13313_512 : block 13313 512 = 206 := by
  exact (block_split 13313 256 256).trans (congrArg₂ (·+·) piece_13313 piece_13569)

private theorem segment_13057_768 : block 13057 768 = 309 := by
  exact (block_split 13057 256 512).trans (congrArg₂ (·+·) piece_13057 segment_13313_512)

private theorem segment_12289_1536 : block 12289 1536 = 621 := by
  exact (block_split 12289 768 768).trans (congrArg₂ (·+·) segment_12289_768 segment_13057_768)

theorem count_12289 : block 12289 1536 = 621 := segment_12289_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_12289
