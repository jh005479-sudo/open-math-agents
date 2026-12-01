import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_3073 : block 3073 256 = 101 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_3329 : block 3329 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_3585 : block 3585 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_3841 : block 3841 256 = 109 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_4097 : block 4097 256 = 107 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_4353 : block 4353 256 = 104 := by decide +kernel

private theorem segment_3329_512 : block 3329 512 = 209 := by
  exact (block_split 3329 256 256).trans (congrArg₂ (·+·) piece_3329 piece_3585)

private theorem segment_3073_768 : block 3073 768 = 310 := by
  exact (block_split 3073 256 512).trans (congrArg₂ (·+·) piece_3073 segment_3329_512)

private theorem segment_4097_512 : block 4097 512 = 211 := by
  exact (block_split 4097 256 256).trans (congrArg₂ (·+·) piece_4097 piece_4353)

private theorem segment_3841_768 : block 3841 768 = 320 := by
  exact (block_split 3841 256 512).trans (congrArg₂ (·+·) piece_3841 segment_4097_512)

private theorem segment_3073_1536 : block 3073 1536 = 630 := by
  exact (block_split 3073 768 768).trans (congrArg₂ (·+·) segment_3073_768 segment_3841_768)

theorem count_3073 : block 3073 1536 = 630 := segment_3073_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_3073
