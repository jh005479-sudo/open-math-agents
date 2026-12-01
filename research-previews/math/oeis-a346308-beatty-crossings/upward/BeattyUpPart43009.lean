import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_43009 : block 43009 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_43265 : block 43265 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_43521 : block 43521 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_43777 : block 43777 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_44033 : block 44033 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_44289 : block 44289 256 = 105 := by decide +kernel

private theorem segment_43265_512 : block 43265 512 = 208 := by
  exact (block_split 43265 256 256).trans (congrArg₂ (·+·) piece_43265 piece_43521)

private theorem segment_43009_768 : block 43009 768 = 313 := by
  exact (block_split 43009 256 512).trans (congrArg₂ (·+·) piece_43009 segment_43265_512)

private theorem segment_44033_512 : block 44033 512 = 209 := by
  exact (block_split 44033 256 256).trans (congrArg₂ (·+·) piece_44033 piece_44289)

private theorem segment_43777_768 : block 43777 768 = 312 := by
  exact (block_split 43777 256 512).trans (congrArg₂ (·+·) piece_43777 segment_44033_512)

private theorem segment_43009_1536 : block 43009 1536 = 625 := by
  exact (block_split 43009 768 768).trans (congrArg₂ (·+·) segment_43009_768 segment_43777_768)

theorem count_43009 : block 43009 1536 = 625 := segment_43009_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_43009
