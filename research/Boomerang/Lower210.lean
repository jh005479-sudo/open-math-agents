import research.Boomerang.B14Part1

namespace A256174Search
/-- No word of fewer than 30 moves returns to 1 after the compulsory initial addition. -/
theorem lower210 (w : List Bool) (len : w.length≤28) :
    run (Rat.divInt 1 210) (true::w) 1≠1 :=
  excluded (by decide) forward14 backward14 w len


end A256174Search
