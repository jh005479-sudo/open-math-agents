import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_15361 : block 15361 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_15617 : block 15617 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_15873 : block 15873 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_16129 : block 16129 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_16385 : block 16385 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_16641 : block 16641 256 = 106 := by decide +kernel

private theorem segment_15617_512 : block 15617 512 = 208 := by
  exact (block_split 15617 256 256).trans (congrArg₂ (·+·) piece_15617 piece_15873)

private theorem segment_15361_768 : block 15361 768 = 314 := by
  exact (block_split 15361 256 512).trans (congrArg₂ (·+·) piece_15361 segment_15617_512)

private theorem segment_16385_512 : block 16385 512 = 210 := by
  exact (block_split 16385 256 256).trans (congrArg₂ (·+·) piece_16385 piece_16641)

private theorem segment_16129_768 : block 16129 768 = 313 := by
  exact (block_split 16129 256 512).trans (congrArg₂ (·+·) piece_16129 segment_16385_512)

private theorem segment_15361_1536 : block 15361 1536 = 627 := by
  exact (block_split 15361 768 768).trans (congrArg₂ (·+·) segment_15361_768 segment_16129_768)

theorem count_15361 : block 15361 1536 = 627 := segment_15361_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_15361
