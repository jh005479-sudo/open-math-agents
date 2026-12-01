import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_46081 : block 46081 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_46337 : block 46337 256 = 100 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_46593 : block 46593 256 = 101 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_46849 : block 46849 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_47105 : block 47105 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_47361 : block 47361 256 = 106 := by decide +kernel

private theorem segment_46337_512 : block 46337 512 = 201 := by
  exact (block_split 46337 256 256).trans (congrArg₂ (·+·) piece_46337 piece_46593)

private theorem segment_46081_768 : block 46081 768 = 304 := by
  exact (block_split 46081 256 512).trans (congrArg₂ (·+·) piece_46081 segment_46337_512)

private theorem segment_47105_512 : block 47105 512 = 212 := by
  exact (block_split 47105 256 256).trans (congrArg₂ (·+·) piece_47105 piece_47361)

private theorem segment_46849_768 : block 46849 768 = 317 := by
  exact (block_split 46849 256 512).trans (congrArg₂ (·+·) piece_46849 segment_47105_512)

private theorem segment_46081_1536 : block 46081 1536 = 621 := by
  exact (block_split 46081 768 768).trans (congrArg₂ (·+·) segment_46081_768 segment_46849_768)

theorem count_46081 : block 46081 1536 = 621 := segment_46081_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_46081
