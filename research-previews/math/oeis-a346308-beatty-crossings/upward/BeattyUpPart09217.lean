import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_9217 : block 9217 256 = 107 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_9473 : block 9473 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_9729 : block 9729 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_9985 : block 9985 256 = 107 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_10241 : block 10241 256 = 107 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_10497 : block 10497 256 = 108 := by decide +kernel

private theorem segment_9473_512 : block 9473 512 = 210 := by
  exact (block_split 9473 256 256).trans (congrArg₂ (·+·) piece_9473 piece_9729)

private theorem segment_9217_768 : block 9217 768 = 317 := by
  exact (block_split 9217 256 512).trans (congrArg₂ (·+·) piece_9217 segment_9473_512)

private theorem segment_10241_512 : block 10241 512 = 215 := by
  exact (block_split 10241 256 256).trans (congrArg₂ (·+·) piece_10241 piece_10497)

private theorem segment_9985_768 : block 9985 768 = 322 := by
  exact (block_split 9985 256 512).trans (congrArg₂ (·+·) piece_9985 segment_10241_512)

private theorem segment_9217_1536 : block 9217 1536 = 639 := by
  exact (block_split 9217 768 768).trans (congrArg₂ (·+·) segment_9217_768 segment_9985_768)

theorem count_9217 : block 9217 1536 = 639 := segment_9217_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_9217
