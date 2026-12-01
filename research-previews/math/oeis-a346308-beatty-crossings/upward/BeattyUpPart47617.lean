import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_47617 : block 47617 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_47873 : block 47873 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_48129 : block 48129 256 = 107 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_48385 : block 48385 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_48641 : block 48641 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_48897 : block 48897 256 = 107 := by decide +kernel

private theorem segment_47873_512 : block 47873 512 = 212 := by
  exact (block_split 47873 256 256).trans (congrArg₂ (·+·) piece_47873 piece_48129)

private theorem segment_47617_768 : block 47617 768 = 318 := by
  exact (block_split 47617 256 512).trans (congrArg₂ (·+·) piece_47617 segment_47873_512)

private theorem segment_48641_512 : block 48641 512 = 212 := by
  exact (block_split 48641 256 256).trans (congrArg₂ (·+·) piece_48641 piece_48897)

private theorem segment_48385_768 : block 48385 768 = 318 := by
  exact (block_split 48385 256 512).trans (congrArg₂ (·+·) piece_48385 segment_48641_512)

private theorem segment_47617_1536 : block 47617 1536 = 636 := by
  exact (block_split 47617 768 768).trans (congrArg₂ (·+·) segment_47617_768 segment_48385_768)

theorem count_47617 : block 47617 1536 = 636 := segment_47617_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_47617
