import research.Boomerang.B20Part15

namespace A256174Search
/-- No word of fewer than 42 moves returns to 1 after the compulsory initial addition. -/
theorem lower420 (w : List Bool) (len : w.length≤40) :
    run (Rat.divInt 1 420) (true::w) 1≠1 :=
  excluded (by decide) forward20 backward20 w len


end A256174Search
