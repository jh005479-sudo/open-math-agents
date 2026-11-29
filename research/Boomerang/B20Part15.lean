import research.Boomerang.B20Part14

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert20_560 : verify mark20 true (-1) 420 ⟨12944877094800,13038080328000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_558 cert20_559
theorem cert20_561 : verify mark20 true (-1) 420 ⟨5450041897473600,5449886460144000⟩ 10=true :=
  by decide +kernel
theorem cert20_562 : verify mark20 true (-1) 420 ⟨5436879274863960,5463017817616800⟩ 9=true :=
  by decide +kernel
theorem cert20_563 : verify mark20 true (-1) 420 ⟨13007185280040,12975920143200⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_561 cert20_562
theorem cert20_564 : verify mark20 true (-1) 420 ⟨30895047960,31043048400⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_560 cert20_563
theorem cert20_565 : verify mark20 true (-1) 420 ⟨5436972848185200,5462924540472000⟩ 10=true :=
  by decide +kernel
theorem cert20_566 : verify mark20 true (-1) 420 ⟨5449948398063960,5449979811376800⟩ 9=true :=
  by decide +kernel
theorem cert20_567 : verify mark20 true (-1) 420 ⟨12976142408040,13006963191600⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_565 cert20_566
theorem cert20_568 : verify mark20 true (-1) 420 ⟨12975993878819,13007111368020⟩ 10=true :=
  by decide +kernel
theorem cert20_569 : verify mark20 true (-1) 420 ⟨30969312781,30968959980⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_567 cert20_568
theorem cert20_570 : verify mark20 true (-1) 420 ⟨73735619,73912020⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_564 cert20_569
theorem cert20_571 : verify mark20 true (-1) 420 ⟨175981,175980⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert20_555 cert20_570
theorem cert20_572 : verify mark20 true (-1) 420 ⟨419,420⟩ 18=true :=
  join (by decide +kernel) rfl rfl cert20_530 cert20_571
theorem backward20 : verify mark20 true (-1) 420 ⟨1,1⟩ 20=true :=
  join (by decide +kernel) rfl rfl cert20_463 cert20_572

end A256174Search
