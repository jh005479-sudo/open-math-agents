import research.A113918Six.Block01
import research.A113918Six.Block02
import research.A113918Six.Block03
import research.A113918Six.Block04
import research.A113918Six.Block05
import research.A113918Six.Block06
import research.A113918Six.Block07
import research.A113918Six.Block08
import research.A113918Six.Block09
import research.A113918Six.Block10
import research.A113918Six.Block11
import research.A113918Six.Block12
import research.A113918Six.Block13
import research.A113918Six.Block14
import research.A113918Six.Block15
import research.A113918Six.Block16
import research.A113918Six.Order

namespace ZeroSplit.BaseSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem part511_checked : part511.every (check 6 table) = true :=
  node_checked part255_checked (by rfl) part510_checked

private theorem part1022_checked : part1022.every (check 6 table) = true :=
  node_checked part766_checked (by rfl) part1021_checked

private theorem part1023_checked : part1023.every (check 6 table) = true :=
  node_checked part511_checked (by rfl) part1022_checked

private theorem part1534_checked : part1534.every (check 6 table) = true :=
  node_checked part1278_checked (by rfl) part1533_checked

private theorem part2045_checked : part2045.every (check 6 table) = true :=
  node_checked part1789_checked (by rfl) part2044_checked

private theorem part2046_checked : part2046.every (check 6 table) = true :=
  node_checked part1534_checked (by rfl) part2045_checked

private theorem part2047_checked : part2047.every (check 6 table) = true :=
  node_checked part1023_checked (by rfl) part2046_checked

private theorem part2558_checked : part2558.every (check 6 table) = true :=
  node_checked part2302_checked (by rfl) part2557_checked

private theorem part3069_checked : part3069.every (check 6 table) = true :=
  node_checked part2813_checked (by rfl) part3068_checked

private theorem part3070_checked : part3070.every (check 6 table) = true :=
  node_checked part2558_checked (by rfl) part3069_checked

private theorem part3581_checked : part3581.every (check 6 table) = true :=
  node_checked part3325_checked (by rfl) part3580_checked

private theorem part4092_checked : part4092.every (check 6 table) = true :=
  node_checked part3836_checked (by rfl) part4091_checked

private theorem part4093_checked : part4093.every (check 6 table) = true :=
  node_checked part3581_checked (by rfl) part4092_checked

private theorem part4094_checked : part4094.every (check 6 table) = true :=
  node_checked part3070_checked (by rfl) part4093_checked

private theorem part4095_checked : part4095.every (check 6 table) = true :=
  node_checked part2047_checked (by rfl) part4094_checked

/-- Exactly the keys in the checked table are reachable. -/
theorem reachable (x : Nat) : Reaches 6 x ↔ x ∈ values :=
  reaches_iff (t := table) (by rfl) part4095_checked x

end ZeroSplit.BaseSix
