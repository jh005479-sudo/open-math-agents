import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_29185 : block 29185 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_29441 : block 29441 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_29697 : block 29697 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_29953 : block 29953 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_30209 : block 30209 256 = 99 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_30465 : block 30465 256 = 102 := by decide +kernel

private theorem segment_29441_512 : block 29441 512 = 209 := by
  exact (block_split 29441 256 256).trans (congrArg₂ (·+·) piece_29441 piece_29697)

private theorem segment_29185_768 : block 29185 768 = 314 := by
  exact (block_split 29185 256 512).trans (congrArg₂ (·+·) piece_29185 segment_29441_512)

private theorem segment_30209_512 : block 30209 512 = 201 := by
  exact (block_split 30209 256 256).trans (congrArg₂ (·+·) piece_30209 piece_30465)

private theorem segment_29953_768 : block 29953 768 = 304 := by
  exact (block_split 29953 256 512).trans (congrArg₂ (·+·) piece_29953 segment_30209_512)

private theorem segment_29185_1536 : block 29185 1536 = 618 := by
  exact (block_split 29185 768 768).trans (congrArg₂ (·+·) segment_29185_768 segment_29953_768)

theorem count_29185 : block 29185 1536 = 618 := segment_29185_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_29185
