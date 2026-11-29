import research.Boomerang.B20Part8

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert20_320 : verify mark20 true (-1) 420 ⟨5463142433280000,5436755251200000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_316 cert20_319
theorem cert20_321 : verify mark20 true (-1) 420 ⟨952143756579993600000,965981762436096000000⟩ 10=true :=
  by decide +kernel
theorem cert20_322 : verify mark20 true (-1) 420 ⟨963709277404769280000,954443713157222400000⟩ 9=true :=
  by decide +kernel
theorem cert20_323 : verify mark20 true (-1) 420 ⟨2272485031326720000,2299956577228800000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_321 cert20_322
theorem cert20_324 : verify mark20 true (-1) 420 ⟨2294532860280192000,2277961118415360000⟩ 10=true :=
  by decide +kernel
theorem cert20_325 : verify mark20 true (-1) 420 ⟨5423716948608000,5476087088640000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_323 cert20_324
theorem cert20_326 : verify mark20 true (-1) 420 ⟨13038302592000,12944655360000⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_320 cert20_325
theorem cert20_327 : verify mark20 true (-1) 420 ⟨30820608000,31116960000⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert20_311 cert20_326
theorem cert20_328 : verify mark20 true (-1) 420 ⟨400903289731607040000000,403766588250547200000000⟩ 10=true :=
  by decide +kernel
theorem cert20_329 : verify mark20 true (-1) 420 ⟨402809767682091840000000,401864638751251200000000⟩ 9=true :=
  by decide +kernel
theorem cert20_330 : verify mark20 true (-1) 420 ⟨956820568455360000000,961349019644160000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_328 cert20_329
theorem cert20_331 : verify mark20 true (-1) 420 ⟨959065425609177600000,959109494692608000000⟩ 10=true :=
  by decide +kernel
theorem cert20_332 : verify mark20 true (-1) 420 ⟨2283594034982400000,2288926237248000000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_330 cert20_331
theorem cert20_333 : verify mark20 true (-1) 420 ⟨956770931925446400000,961398420929856000000⟩ 10=true :=
  by decide +kernel
theorem cert20_334 : verify mark20 true (-1) 420 ⟨959114944797035040000,959059975784803200000⟩ 9=true :=
  by decide +kernel
theorem cert20_335 : verify mark20 true (-1) 420 ⟨2283476132820960000,2289043859356800000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_333 cert20_334
theorem cert20_336 : verify mark20 true (-1) 420 ⟨5450104427040000,5449824374400000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_332 cert20_335
theorem cert20_337 : verify mark20 true (-1) 420 ⟨954465538592966400000,963687347167104000000⟩ 10=true :=
  by decide +kernel
theorem cert20_338 : verify mark20 true (-1) 420 ⟨961409347090254720000,956760032276697600000⟩ 9=true :=
  by decide +kernel
theorem cert20_339 : verify mark20 true (-1) 420 ⟨2278000076849280000,2294493683731200000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_337 cert20_338
theorem cert20_340 : verify mark20 true (-1) 420 ⟨2289056866690608000,2283463157048640000⟩ 10=true :=
  by decide +kernel
theorem cert20_341 : verify mark20 true (-1) 420 ⟨5436817040592000,5463080199360000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_339 cert20_340
theorem cert20_342 : verify mark20 true (-1) 420 ⟨13007333808000,12975772320000⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_336 cert20_341
theorem cert20_343 : verify mark20 true (-1) 420 ⟨952149245611737600000,965976273404352000000⟩ 10=true :=
  by decide +kernel
theorem cert20_344 : verify mark20 true (-1) 420 ⟨963703775335019040000,954449189119843200000⟩ 9=true :=
  by decide +kernel
theorem cert20_345 : verify mark20 true (-1) 420 ⟨2272498069332960000,2299943508105600000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_343 cert20_344
theorem cert20_346 : verify mark20 true (-1) 420 ⟨2294519760188208000,2277974125304640000⟩ 10=true :=
  by decide +kernel
theorem cert20_347 : verify mark20 true (-1) 420 ⟨5423747917392000,5476055971680000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_345 cert20_346
theorem cert20_348 : verify mark20 true (-1) 420 ⟨2289069935813808000,2283450181276320000⟩ 10=true :=
  by decide +kernel
theorem cert20_349 : verify mark20 true (-1) 420 ⟨2277987070033558800,2294506721959704000⟩ 9=true :=
  by decide +kernel
theorem cert20_350 : verify mark20 true (-1) 420 ⟨5463111242761200,5436786145896000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_348 cert20_349
theorem cert20_351 : verify mark20 true (-1) 420 ⟨12944728918800,13038228504000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_347 cert20_350
theorem cert20_352 : verify mark20 true (-1) 420 ⟨31043401200,30894696000⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert20_342 cert20_351
theorem cert20_353 : verify mark20 true (-1) 420 ⟨73558800,74088000⟩ 17=true :=
  join (by decide +kernel) rfl rfl cert20_327 cert20_352
theorem cert20_354 : verify mark20 true (-1) 420 ⟨399925802958635520000000,404734853450188800000000⟩ 10=true :=
  by decide +kernel
theorem cert20_355 : verify mark20 true (-1) 420 ⟨403780354742161152000000,400889457371612160000000⟩ 9=true :=
  by decide +kernel
theorem cert20_356 : verify mark20 true (-1) 420 ⟨954498708027648000000,963654412976640000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_354 cert20_355
theorem cert20_357 : verify mark20 true (-1) 420 ⟨961376334111648000000,956793123296640000000⟩ 10=true :=
  by decide +kernel
theorem cert20_358 : verify mark20 true (-1) 420 ⟨2278078864992000000,2294415268992000000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_356 cert20_357
theorem cert20_359 : verify mark20 true (-1) 420 ⟨959087329459660800000,959087538565632000000⟩ 10=true :=
  by decide +kernel

end A256174Search
