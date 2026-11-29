import research.Boomerang.B20Part9

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert20_360 : verify mark20 true (-1) 420 ⟨956798560300826880000,961370871218150400000⟩ 9=true :=
  by decide +kernel
theorem cert20_361 : verify mark20 true (-1) 420 ⟨2288978264805120000,2283541758489600000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_359 cert20_360
theorem cert20_362 : verify mark20 true (-1) 420 ⟨5437004186880000,5462893497600000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_358 cert20_361
theorem cert20_363 : verify mark20 true (-1) 420 ⟨956787399020678400000,961381953834624000000⟩ 10=true :=
  by decide +kernel
theorem cert20_364 : verify mark20 true (-1) 420 ⟨959098438587784320000,959076403672665600000⟩ 9=true :=
  by decide +kernel
theorem cert20_365 : verify mark20 true (-1) 420 ⟨2283515246839680000,2289004651987200000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_363 cert20_364
theorem cert20_366 : verify mark20 true (-1) 420 ⟨2283554734706448000,2288965257915840000⟩ 10=true :=
  by decide +kernel
theorem cert20_367 : verify mark20 true (-1) 420 ⟨5449917280752000,5450011076160000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_365 cert20_366
theorem cert20_368 : verify mark20 true (-1) 420 ⟨12976216848000,13006889280000⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_362 cert20_367
theorem cert20_369 : verify mark20 true (-1) 420 ⟨954476542794700800000,963676369103616000000⟩ 10=true :=
  by decide +kernel
theorem cert20_370 : verify mark20 true (-1) 420 ⟨961398342888520320000,956771010340185600000⟩ 9=true :=
  by decide +kernel
theorem cert20_371 : verify mark20 true (-1) 420 ⟨2278026215095680000,2294467545484800000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_369 cert20_370
theorem cert20_372 : verify mark20 true (-1) 420 ⟨2289030666358464000,2283489233061120000⟩ 10=true :=
  by decide +kernel
theorem cert20_373 : verify mark20 true (-1) 420 ⟨5436879126336000,5463017965440000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_371 cert20_372
theorem cert20_374 : verify mark20 true (-1) 420 ⟨2283567772860864000,2288952251026560000⟩ 10=true :=
  by decide +kernel
theorem cert20_375 : verify mark20 true (-1) 420 ⟨2283502208980910400,2289017659172832000⟩ 9=true :=
  by decide +kernel
theorem cert20_376 : verify mark20 true (-1) 420 ⟨5450042045649600,5449886311968000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_374 cert20_375
theorem cert20_377 : verify mark20 true (-1) 420 ⟨12975919790400,13007185632000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_373 cert20_376
theorem cert20_378 : verify mark20 true (-1) 420 ⟨30969489600,30968784000⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert20_368 cert20_377
theorem cert20_379 : verify mark20 true (-1) 420 ⟨952154760781728000000,965970784372608000000⟩ 10=true :=
  by decide +kernel
theorem cert20_380 : verify mark20 true (-1) 420 ⟨963698273203034880000,954454691220710400000⟩ 9=true :=
  by decide +kernel
theorem cert20_381 : verify mark20 true (-1) 420 ⟨2272511169573120000,2299930438982400000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_379 cert20_380
theorem cert20_382 : verify mark20 true (-1) 420 ⟨2294506659948048000,2277987194427840000⟩ 10=true :=
  by decide +kernel
theorem cert20_383 : verify mark20 true (-1) 420 ⟨5423779034352000,5476024854720000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_381 cert20_382
theorem cert20_384 : verify mark20 true (-1) 420 ⟨2289056804604864000,2283463219282560000⟩ 10=true :=
  by decide +kernel
theorem cert20_385 : verify mark20 true (-1) 420 ⟨2278000139230670400,2294493621793632000⟩ 9=true :=
  by decide +kernel
theorem cert20_386 : verify mark20 true (-1) 420 ⟨5463080051889600,5436817188768000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_384 cert20_385
theorem cert20_387 : verify mark20 true (-1) 420 ⟨12944802830400,13038154416000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_383 cert20_386
theorem cert20_388 : verify mark20 true (-1) 420 ⟨2283580872952848000,2288939244137280000⟩ 10=true :=
  by decide +kernel
theorem cert20_389 : verify mark20 true (-1) 420 ⟨2283489170974670400,2289030728296032000⟩ 9=true :=
  by decide +kernel
theorem cert20_390 : verify mark20 true (-1) 420 ⟨5450073162609600,5449855343184000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_388 cert20_389
theorem cert20_391 : verify mark20 true (-1) 420 ⟨5436848083639560,5463049008664800⟩ 10=true :=
  by decide +kernel
theorem cert20_392 : verify mark20 true (-1) 420 ⟨13007259544440,12975846055200⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_390 cert20_391
theorem cert20_393 : verify mark20 true (-1) 420 ⟨30894871560,31043224800⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_387 cert20_392
theorem cert20_394 : verify mark20 true (-1) 420 ⟨73912440,73735200⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert20_378 cert20_393
theorem cert20_395 : verify mark20 true (-1) 420 ⟨175560,176400⟩ 18=true :=
  join (by decide +kernel) rfl rfl cert20_353 cert20_394
theorem cert20_396 : verify mark20 true (-1) 420 ⟨398943705398999040000000,405703118649830400000000⟩ 10=true :=
  by decide +kernel
theorem cert20_397 : verify mark20 true (-1) 420 ⟨404750952780293952000000,399909665205308160000000⟩ 9=true :=
  by decide +kernel
theorem cert20_398 : verify mark20 true (-1) 420 ⟨952165869536448000000,965959806309120000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_396 cert20_397
theorem cert20_399 : verify mark20 true (-1) 420 ⟨963687268752364800000,954465773837184000000⟩ 10=true :=
  by decide +kernel

end A256174Search
