import research.Boomerang.B21Part24

namespace A256174Search
/-- No word of fewer than 44 moves returns to 1 after the compulsory initial addition. -/
theorem lower462 (w : List Bool) (len : w.length≤42) :
    run (Rat.divInt 1 462) (true::w) 1≠1 :=
  excluded (by decide) forward21 backward21 w len


end A256174Search
