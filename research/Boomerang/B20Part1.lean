import research.Boomerang.Labels20

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert20_0 : verify mark20 false (1) 420 ⟨73615653904431421440000000000,71736832111046860800000000000⟩ 10=true :=
  by decide +kernel
theorem cert20_1 : verify mark20 false (1) 420 ⟨71911700806102133760000000000,73444851923214643200000000000⟩ 9=true :=
  by decide +kernel
theorem cert20_2 : verify mark20 false (1) 420 ⟨174868695055272960000000000,170801981216778240000000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_0 cert20_1
theorem cert20_3 : verify mark20 false (1) 420 ⟨171217366987424486400000000,174462023671423488000000000⟩ 10=true :=
  by decide +kernel
theorem cert20_4 : verify mark20 false (1) 420 ⟨415385770646246400000000,406671383849472000000000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_2 cert20_3
theorem cert20_5 : verify mark20 false (1) 420 ⟨171630816227671449600000000,174055352287574016000000000⟩ 10=true :=
  by decide +kernel
theorem cert20_6 : verify mark20 false (1) 420 ⟨174463010379769789440000000,171216398722224844800000000⟩ 9=true :=
  by decide +kernel
theorem cert20_7 : verify mark20 false (1) 420 ⟨407658092195773440000000,414417505446604800000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_5 cert20_6
theorem cert20_8 : verify mark20 false (1) 420 ⟨986708346301440000000,968265199641600000000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_4 cert20_7
theorem cert20_9 : verify mark20 false (1) 420 ⟨172042328937519129600000000,173648680903724544000000000⟩ 10=true :=
  by decide +kernel
theorem cert20_10 : verify mark20 false (1) 420 ⟨174057321093479953920000000,171628879697272166400000000⟩ 9=true :=
  by decide +kernel
theorem cert20_11 : verify mark20 false (1) 420 ⟨408640189755409920000000,413449240246963200000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_9 cert20_10
theorem cert20_12 : verify mark20 false (1) 420 ⟨414419849263159488000000,407655786802440960000000⟩ 10=true :=
  by decide +kernel
theorem cert20_13 : verify mark20 false (1) 420 ⟨970609016196288000000,984402952968960000000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_11 cert20_12
theorem cert20_14 : verify mark20 false (1) 420 ⟨2343816554688000000,2305393332480000000⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_8 cert20_13
theorem cert20_15 : verify mark20 false (1) 420 ⟨172451905116967526400000000,173242009519875072000000000⟩ 10=true :=
  by decide +kernel
theorem cert20_16 : verify mark20 false (1) 420 ⟨173651627196403453440000000,172039424141920204800000000⟩ 9=true :=
  by decide +kernel
theorem cert20_17 : verify mark20 false (1) 420 ⟨409617676528381440000000,412480975047321600000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_15 cert20_16
theorem cert20_18 : verify mark20 false (1) 420 ⟨413453916902009088000000,408635578968744960000000⟩ 10=true :=
  by decide +kernel
theorem cert20_19 : verify mark20 false (1) 420 ⟨972941854687488000000,982097559636480000000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_17 cert20_18
theorem cert20_20 : verify mark20 false (1) 420 ⟨414422182101650688000000,407653481409108480000000⟩ 10=true :=
  by decide +kernel
theorem cert20_21 : verify mark20 false (1) 420 ⟨408637889929523923200000,413451578574486144000000⟩ 9=true :=
  by decide +kernel
theorem cert20_22 : verify mark20 false (1) 420 ⟨984408520415443200000,970603527164544000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_20 cert20_21
theorem cert20_23 : verify mark20 false (1) 420 ⟨2310960778963200000,2338327522944000000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_19 cert20_22
theorem cert20_24 : verify mark20 false (1) 420 ⟨5567446483200000,5489031744000000⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert20_14 cert20_23
theorem cert20_25 : verify mark20 false (1) 420 ⟨172859544766016640000000000,172835338136025600000000000⟩ 10=true :=
  by decide +kernel
theorem cert20_26 : verify mark20 false (1) 420 ⟨173245928688540288000000000,172448032056168960000000000⟩ 9=true :=
  by decide +kernel
theorem cert20_27 : verify mark20 false (1) 420 ⟨410590552514688000000000,411512709847680000000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_25 cert20_26
theorem cert20_28 : verify mark20 false (1) 420 ⟨412487973562795200000000,409610760348384000000000⟩ 10=true :=
  by decide +kernel
theorem cert20_29 : verify mark20 false (1) 420 ⟨975263715115200000000,979792166304000000000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_27 cert20_28
theorem cert20_30 : verify mark20 false (1) 420 ⟨413458571600928000000000,408630968182080000000000⟩ 10=true :=
  by decide +kernel
theorem cert20_31 : verify mark20 false (1) 420 ⟨409613076850471200000000,412485640724304000000000⟩ 9=true :=
  by decide +kernel
theorem cert20_32 : verify mark20 false (1) 420 ⟨982108668391200000000,972930876624000000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_30 cert20_31
theorem cert20_33 : verify mark20 false (1) 420 ⟨2316502087200000000,2332838491200000000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_29 cert20_32
theorem cert20_34 : verify mark20 false (1) 420 ⟨414424503962078400000000,407651176015776000000000⟩ 10=true :=
  by decide +kernel
theorem cert20_35 : verify mark20 false (1) 420 ⟨408635590077499680000000,413453905923945600000000⟩ 9=true :=
  by decide +kernel
theorem cert20_36 : verify mark20 false (1) 420 ⟨984414061723680000000,970598038132800000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_34 cert20_35
theorem cert20_37 : verify mark20 false (1) 420 ⟨972936378880452000000,982103114013840000000⟩ 10=true :=
  by decide +kernel
theorem cert20_38 : verify mark20 false (1) 420 ⟨2338340747652000000,2310947709840000000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_36 cert20_37
theorem cert20_39 : verify mark20 false (1) 420 ⟨5502256452000000,5554377360000000⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_33 cert20_38

end A256174Search
