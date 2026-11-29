import research.Boomerang.B20Part12

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert20_480 : verify mark20 true (-1) 420 ⟨956754543244953600000,961414888025088000000⟩ 9=true :=
  by decide +kernel
theorem cert20_481 : verify mark20 true (-1) 420 ⟨2289083066726400000,2283437205504000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_479 cert20_480
theorem cert20_482 : verify mark20 true (-1) 420 ⟨2277974063070720000,2294519821977600000⟩ 10=true :=
  by decide +kernel
theorem cert20_483 : verify mark20 true (-1) 420 ⟨5463142433280000,5436755251200000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_481 cert20_482
theorem cert20_484 : verify mark20 true (-1) 420 ⟨2272485031326720000,2299956577228800000⟩ 10=true :=
  by decide +kernel
theorem cert20_485 : verify mark20 true (-1) 420 ⟨2294532860280192000,2277961118415360000⟩ 9=true :=
  by decide +kernel
theorem cert20_486 : verify mark20 true (-1) 420 ⟨5423716948608000,5476087088640000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_484 cert20_485
theorem cert20_487 : verify mark20 true (-1) 420 ⟨13038302592000,12944655360000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_483 cert20_486
theorem cert20_488 : verify mark20 true (-1) 420 ⟨30820608000,31116960000⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert20_478 cert20_487
theorem cert20_489 : verify mark20 true (-1) 420 ⟨956820568455360000000,961349019644160000000⟩ 10=true :=
  by decide +kernel
theorem cert20_490 : verify mark20 true (-1) 420 ⟨959065425609177600000,959109494692608000000⟩ 9=true :=
  by decide +kernel
theorem cert20_491 : verify mark20 true (-1) 420 ⟨2283594034982400000,2288926237248000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_489 cert20_490
theorem cert20_492 : verify mark20 true (-1) 420 ⟨2283476132820960000,2289043859356800000⟩ 10=true :=
  by decide +kernel
theorem cert20_493 : verify mark20 true (-1) 420 ⟨5450104427040000,5449824374400000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_491 cert20_492
theorem cert20_494 : verify mark20 true (-1) 420 ⟨2278000076849280000,2294493683731200000⟩ 10=true :=
  by decide +kernel
theorem cert20_495 : verify mark20 true (-1) 420 ⟨2289056866690608000,2283463157048640000⟩ 9=true :=
  by decide +kernel
theorem cert20_496 : verify mark20 true (-1) 420 ⟨5436817040592000,5463080199360000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_494 cert20_495
theorem cert20_497 : verify mark20 true (-1) 420 ⟨13007333808000,12975772320000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_493 cert20_496
theorem cert20_498 : verify mark20 true (-1) 420 ⟨2272498069332960000,2299943508105600000⟩ 10=true :=
  by decide +kernel
theorem cert20_499 : verify mark20 true (-1) 420 ⟨2294519760188208000,2277974125304640000⟩ 9=true :=
  by decide +kernel
theorem cert20_500 : verify mark20 true (-1) 420 ⟨5423747917392000,5476055971680000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_498 cert20_499
theorem cert20_501 : verify mark20 true (-1) 420 ⟨5463111242761200,5436786145896000⟩ 10=true :=
  by decide +kernel
theorem cert20_502 : verify mark20 true (-1) 420 ⟨12944728918800,13038228504000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_500 cert20_501
theorem cert20_503 : verify mark20 true (-1) 420 ⟨31043401200,30894696000⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_497 cert20_502
theorem cert20_504 : verify mark20 true (-1) 420 ⟨73558800,74088000⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert20_488 cert20_503
theorem cert20_505 : verify mark20 true (-1) 420 ⟨954498708027648000000,963654412976640000000⟩ 10=true :=
  by decide +kernel
theorem cert20_506 : verify mark20 true (-1) 420 ⟨961376334111648000000,956793123296640000000⟩ 9=true :=
  by decide +kernel
theorem cert20_507 : verify mark20 true (-1) 420 ⟨2278078864992000000,2294415268992000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_505 cert20_506
theorem cert20_508 : verify mark20 true (-1) 420 ⟨2288978264805120000,2283541758489600000⟩ 10=true :=
  by decide +kernel
theorem cert20_509 : verify mark20 true (-1) 420 ⟨5437004186880000,5462893497600000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_507 cert20_508
theorem cert20_510 : verify mark20 true (-1) 420 ⟨2283515246839680000,2289004651987200000⟩ 10=true :=
  by decide +kernel
theorem cert20_511 : verify mark20 true (-1) 420 ⟨2283554734706448000,2288965257915840000⟩ 9=true :=
  by decide +kernel
theorem cert20_512 : verify mark20 true (-1) 420 ⟨5449917280752000,5450011076160000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_510 cert20_511
theorem cert20_513 : verify mark20 true (-1) 420 ⟨12976216848000,13006889280000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_509 cert20_512
theorem cert20_514 : verify mark20 true (-1) 420 ⟨2278026215095680000,2294467545484800000⟩ 10=true :=
  by decide +kernel
theorem cert20_515 : verify mark20 true (-1) 420 ⟨2289030666358464000,2283489233061120000⟩ 9=true :=
  by decide +kernel
theorem cert20_516 : verify mark20 true (-1) 420 ⟨5436879126336000,5463017965440000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_514 cert20_515
theorem cert20_517 : verify mark20 true (-1) 420 ⟨5450042045649600,5449886311968000⟩ 10=true :=
  by decide +kernel
theorem cert20_518 : verify mark20 true (-1) 420 ⟨12975919790400,13007185632000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_516 cert20_517
theorem cert20_519 : verify mark20 true (-1) 420 ⟨30969489600,30968784000⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_513 cert20_518

end A256174Search
