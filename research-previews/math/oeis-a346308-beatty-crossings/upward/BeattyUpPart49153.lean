import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_49153 : block 49153 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_49409 : block 49409 256 = 101 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_49665 : block 49665 256 = 101 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_49921 : block 49921 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_50177 : block 50177 256 = 107 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_50433 : block 50433 256 = 107 := by decide +kernel

private theorem segment_49409_512 : block 49409 512 = 202 := by
  exact (block_split 49409 256 256).trans (congrArg₂ (·+·) piece_49409 piece_49665)

private theorem segment_49153_768 : block 49153 768 = 307 := by
  exact (block_split 49153 256 512).trans (congrArg₂ (·+·) piece_49153 segment_49409_512)

private theorem segment_50177_512 : block 50177 512 = 214 := by
  exact (block_split 50177 256 256).trans (congrArg₂ (·+·) piece_50177 piece_50433)

private theorem segment_49921_768 : block 49921 768 = 317 := by
  exact (block_split 49921 256 512).trans (congrArg₂ (·+·) piece_49921 segment_50177_512)

private theorem segment_49153_1536 : block 49153 1536 = 624 := by
  exact (block_split 49153 768 768).trans (congrArg₂ (·+·) segment_49153_768 segment_49921_768)

theorem count_49153 : block 49153 1536 = 624 := segment_49153_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_49153
