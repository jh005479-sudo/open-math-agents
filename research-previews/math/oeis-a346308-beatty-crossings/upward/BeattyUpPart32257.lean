import BeattyUpCore
namespace BeattySharpUpward
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_32257 : block 32257 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_32513 : block 32513 256 = 105 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_32769 : block 32769 256 = 104 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_33025 : block 33025 256 = 106 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_33281 : block 33281 256 = 103 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem piece_33537 : block 33537 256 = 102 := by decide +kernel

private theorem segment_32513_512 : block 32513 512 = 209 := by
  exact (block_split 32513 256 256).trans (congrArg₂ (·+·) piece_32513 piece_32769)

private theorem segment_32257_768 : block 32257 768 = 314 := by
  exact (block_split 32257 256 512).trans (congrArg₂ (·+·) piece_32257 segment_32513_512)

private theorem segment_33281_512 : block 33281 512 = 205 := by
  exact (block_split 33281 256 256).trans (congrArg₂ (·+·) piece_33281 piece_33537)

private theorem segment_33025_768 : block 33025 768 = 311 := by
  exact (block_split 33025 256 512).trans (congrArg₂ (·+·) piece_33025 segment_33281_512)

private theorem segment_32257_1536 : block 32257 1536 = 625 := by
  exact (block_split 32257 768 768).trans (congrArg₂ (·+·) segment_32257_768 segment_33025_768)

theorem count_32257 : block 32257 1536 = 625 := segment_32257_1536
end BeattySharpUpward
#print axioms BeattySharpUpward.count_32257
