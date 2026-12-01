import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_38401 : block 38401 256 = 101 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_38657 : block 38657 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_38913 : block 38913 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_39169 : block 39169 256 = 107 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_39425 : block 39425 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_39681 : block 39681 256 = 106 := by decide +kernel

private theorem segment_38657_512 : block 38657 512 = 211 := by
  exact (block_split 38657 256 256).trans (congrArg₂ (·+·) piece_38657 piece_38913)

private theorem segment_38401_768 : block 38401 768 = 312 := by
  exact (block_split 38401 256 512).trans (congrArg₂ (·+·) piece_38401 segment_38657_512)

private theorem segment_39425_512 : block 39425 512 = 211 := by
  exact (block_split 39425 256 256).trans (congrArg₂ (·+·) piece_39425 piece_39681)

private theorem segment_39169_768 : block 39169 768 = 318 := by
  exact (block_split 39169 256 512).trans (congrArg₂ (·+·) piece_39169 segment_39425_512)

private theorem segment_38401_1536 : block 38401 1536 = 630 := by
  exact (block_split 38401 768 768).trans (congrArg₂ (·+·) segment_38401_768 segment_39169_768)

theorem count_38401 : block 38401 1536 = 630 := segment_38401_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_38401
