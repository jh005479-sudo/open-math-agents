import research.Boomerang.Labels14

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert14_0 : verify mark14 false (1) 210 ⟨418134150000,408410100000⟩ 10=true :=
  by decide +kernel
theorem cert14_1 : verify mark14 false (1) 210 ⟨410391954000,416189340000⟩ 9=true :=
  by decide +kernel
theorem cert14_2 : verify mark14 false (1) 210 ⟨1981854000,1944810000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert14_0 cert14_1
theorem cert14_3 : verify mark14 false (1) 210 ⟨1954203300,1972593000⟩ 10=true :=
  by decide +kernel
theorem cert14_4 : verify mark14 false (1) 210 ⟨9393300,9261000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert14_2 cert14_3
theorem cert14_5 : verify mark14 false (1) 210 ⟨1963508400,1963332000⟩ 10=true :=
  by decide +kernel
theorem cert14_6 : verify mark14 false (1) 210 ⟨1972637520,1954159200⟩ 9=true :=
  by decide +kernel
theorem cert14_7 : verify mark14 false (1) 210 ⟨9305520,9349200⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert14_5 cert14_6
theorem cert14_8 : verify mark14 false (1) 210 ⟨44520,44100⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert14_4 cert14_7
theorem cert14_9 : verify mark14 false (1) 210 ⟨1972725300,1954071000⟩ 10=true :=
  by decide +kernel
theorem cert14_10 : verify mark14 false (1) 210 ⟨1963420620,1963420200⟩ 9=true :=
  by decide +kernel
theorem cert14_11 : verify mark14 false (1) 210 ⟨9349620,9305100⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert14_9 cert14_10
theorem cert14_12 : verify mark14 false (1) 210 ⟨9349411,9305310⟩ 10=true :=
  by decide +kernel
theorem cert14_13 : verify mark14 false (1) 210 ⟨44311,44310⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert14_11 cert14_12
theorem forward14 : verify mark14 false (1) 210 ⟨211,210⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert14_8 cert14_13
theorem cert14_15 : verify mark14 true (-1) 210 ⟨1907766000,1944810000⟩ 10=true :=
  by decide +kernel
theorem cert14_16 : verify mark14 true (-1) 210 ⟨1935681300,1917027000⟩ 9=true :=
  by decide +kernel
theorem cert14_17 : verify mark14 true (-1) 210 ⟨9128700,9261000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert14_15 cert14_16
theorem cert14_18 : verify mark14 true (-1) 210 ⟨9217320,9172800⟩ 10=true :=
  by decide +kernel
theorem cert14_19 : verify mark14 true (-1) 210 ⟨43680,44100⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert14_17 cert14_18
theorem cert14_20 : verify mark14 true (-1) 210 ⟨9173220,9216900⟩ 10=true :=
  by decide +kernel
theorem cert14_21 : verify mark14 true (-1) 210 ⟨9173009,9217110⟩ 9=true :=
  by decide +kernel
theorem cert14_22 : verify mark14 true (-1) 210 ⟨43891,43890⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert14_20 cert14_21
theorem cert14_23 : verify mark14 true (-1) 210 ⟨209,210⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert14_19 cert14_22
theorem cert14_24 : verify mark14 true (-1) 210 ⟨9128700,9261000⟩ 10=true :=
  by decide +kernel
theorem cert14_25 : verify mark14 true (-1) 210 ⟨9217320,9172800⟩ 9=true :=
  by decide +kernel
theorem cert14_26 : verify mark14 true (-1) 210 ⟨43680,44100⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert14_24 cert14_25
theorem cert14_27 : verify mark14 true (-1) 210 ⟨43891,43890⟩ 10=true :=
  by decide +kernel
theorem cert14_28 : verify mark14 true (-1) 210 ⟨209,210⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert14_26 cert14_27
theorem backward14 : verify mark14 true (-1) 210 ⟨1,1⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert14_23 cert14_28

end A256174Search
