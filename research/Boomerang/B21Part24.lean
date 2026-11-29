import research.Boomerang.B21Part23

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert21_920 : verify mark21 true (-1) 462 ⟨9661192346741628,9661238299528200⟩ 10=true :=
  by decide +kernel
theorem cert21_921 : verify mark21 true (-1) 462 ⟨20911771211100,20956935320244⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_919 cert21_920
theorem cert21_922 : verify mark21 true (-1) 462 ⟨9640189852866804,9682195234848444⟩ 10=true :=
  by decide +kernel
theorem cert21_923 : verify mark21 true (-1) 462 ⟨9661283661286951,9661146985409766⟩ 9=true :=
  by decide +kernel
theorem cert21_924 : verify mark21 true (-1) 462 ⟨20911573561493,20957132542962⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_922 cert21_923
theorem cert21_925 : verify mark21 true (-1) 462 ⟨45361758751,45361331862⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_921 cert21_924
theorem cert21_926 : verify mark21 true (-1) 462 ⟨98184701,98398146⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_916 cert21_925
theorem cert21_927 : verify mark21 true (-1) 462 ⟨212983,212982⟩ 17=true :=
  join (by decide +kernel) rfl rfl cert21_901 cert21_926
theorem cert21_928 : verify mark21 true (-1) 462 ⟨461,462⟩ 19=true :=
  join (by decide +kernel) rfl rfl cert21_860 cert21_927
theorem backward21 : verify mark21 true (-1) 462 ⟨1,1⟩ 21=true :=
  join (by decide +kernel) rfl rfl cert21_751 cert21_928

end A256174Search
