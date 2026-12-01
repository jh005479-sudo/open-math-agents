import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_24577 : block 24577 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_24833 : block 24833 256 = 102 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_25089 : block 25089 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_25345 : block 25345 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_25601 : block 25601 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_25857 : block 25857 256 = 107 := by decide +kernel

private theorem segment_24833_512 : block 24833 512 = 206 := by
  exact (block_split 24833 256 256).trans (congrArg₂ (·+·) piece_24833 piece_25089)

private theorem segment_24577_768 : block 24577 768 = 309 := by
  exact (block_split 24577 256 512).trans (congrArg₂ (·+·) piece_24577 segment_24833_512)

private theorem segment_25601_512 : block 25601 512 = 212 := by
  exact (block_split 25601 256 256).trans (congrArg₂ (·+·) piece_25601 piece_25857)

private theorem segment_25345_768 : block 25345 768 = 316 := by
  exact (block_split 25345 256 512).trans (congrArg₂ (·+·) piece_25345 segment_25601_512)

private theorem segment_24577_1536 : block 24577 1536 = 625 := by
  exact (block_split 24577 768 768).trans (congrArg₂ (·+·) segment_24577_768 segment_25345_768)

theorem count_24577 : block 24577 1536 = 625 := segment_24577_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_24577
