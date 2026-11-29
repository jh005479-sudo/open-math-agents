import research.Boomerang.B20Part11

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert20_440 : verify mark20 true (-1) 420 ⟨2294493559559712000,2278000325784960000⟩ 10=true :=
  by decide +kernel
theorem cert20_441 : verify mark20 true (-1) 420 ⟨5423810299488000,5475993737760000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_439 cert20_440
theorem cert20_442 : verify mark20 true (-1) 420 ⟨2289043673099568000,2283476319522720000⟩ 10=true :=
  by decide +kernel
theorem cert20_443 : verify mark20 true (-1) 420 ⟨2278013270662054800,2294480521479384000⟩ 9=true :=
  by decide +kernel
theorem cert20_444 : verify mark20 true (-1) 420 ⟨5463048860665200,5436848379816000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_442 cert20_443
theorem cert20_445 : verify mark20 true (-1) 420 ⟨12944877094800,13038080328000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_441 cert20_444
theorem cert20_446 : verify mark20 true (-1) 420 ⟨2283567710478768000,2288952313260480000⟩ 10=true :=
  by decide +kernel
theorem cert20_447 : verify mark20 true (-1) 420 ⟨2283502271363006400,2289017596938912000⟩ 9=true :=
  by decide +kernel
theorem cert20_448 : verify mark20 true (-1) 420 ⟨5450041897473600,5449886460144000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_446 cert20_447
theorem cert20_449 : verify mark20 true (-1) 420 ⟨5436879274863960,5463017817616800⟩ 10=true :=
  by decide +kernel
theorem cert20_450 : verify mark20 true (-1) 420 ⟨13007185280040,12975920143200⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_448 cert20_449
theorem cert20_451 : verify mark20 true (-1) 420 ⟨30895047960,31043048400⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_445 cert20_450
theorem cert20_452 : verify mark20 true (-1) 420 ⟨2278065671697312000,2294428306998240000⟩ 10=true :=
  by decide +kernel
theorem cert20_453 : verify mark20 true (-1) 420 ⟨2288991334150054800,2283528596237784000⟩ 9=true :=
  by decide +kernel
theorem cert20_454 : verify mark20 true (-1) 420 ⟨5436972848185200,5462924540472000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_452 cert20_453
theorem cert20_455 : verify mark20 true (-1) 420 ⟨5449948398063960,5449979811376800⟩ 10=true :=
  by decide +kernel
theorem cert20_456 : verify mark20 true (-1) 420 ⟨12976142408040,13006963191600⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_454 cert20_455
theorem cert20_457 : verify mark20 true (-1) 420 ⟨5436910317735960,5462986774568400⟩ 10=true :=
  by decide +kernel
theorem cert20_458 : verify mark20 true (-1) 420 ⟨5450010780689581,5449917429103980⟩ 9=true :=
  by decide +kernel
theorem cert20_459 : verify mark20 true (-1) 420 ⟨12975993878819,13007111368020⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_457 cert20_458
theorem cert20_460 : verify mark20 true (-1) 420 ⟨30969312781,30968959980⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_456 cert20_459
theorem cert20_461 : verify mark20 true (-1) 420 ⟨73735619,73912020⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert20_451 cert20_460
theorem cert20_462 : verify mark20 true (-1) 420 ⟨175981,175980⟩ 17=true :=
  join (by decide +kernel) rfl rfl cert20_436 cert20_461
theorem cert20_463 : verify mark20 true (-1) 420 ⟨419,420⟩ 19=true :=
  join (by decide +kernel) rfl rfl cert20_395 cert20_462
theorem cert20_464 : verify mark20 true (-1) 420 ⟨397956997052697600000000,406671383849472000000000⟩ 10=true :=
  by decide +kernel
theorem cert20_465 : verify mark20 true (-1) 420 ⟨405721561796490240000000,398925262252339200000000⟩ 9=true :=
  by decide +kernel
theorem cert20_466 : verify mark20 true (-1) 420 ⟨949822052981760000000,968265199641600000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_464 cert20_465
theorem cert20_467 : verify mark20 true (-1) 420 ⟨965998229531328000000,952127446314240000000⟩ 10=true :=
  by decide +kernel
theorem cert20_468 : verify mark20 true (-1) 420 ⟨2266970110272000000,2305393332480000000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_466 cert20_467
theorem cert20_469 : verify mark20 true (-1) 420 ⟨963720281357568000000,954432839646720000000⟩ 10=true :=
  by decide +kernel
theorem cert20_470 : verify mark20 true (-1) 420 ⟨952132856931244800000,965992740499584000000⟩ 9=true :=
  by decide +kernel
theorem cert20_471 : verify mark20 true (-1) 420 ⟨2299982715475200000,2272459142016000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_469 cert20_470
theorem cert20_472 : verify mark20 true (-1) 420 ⟨5410617004800000,5489031744000000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_468 cert20_471
theorem cert20_473 : verify mark20 true (-1) 420 ⟨961431355120320000000,956738232979200000000⟩ 10=true :=
  by decide +kernel
theorem cert20_474 : verify mark20 true (-1) 420 ⟨954443687018976000000,963709303294080000000⟩ 9=true :=
  by decide +kernel
theorem cert20_475 : verify mark20 true (-1) 420 ⟨2294545960224000000,2277948173760000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_473 cert20_474
theorem cert20_476 : verify mark20 true (-1) 420 ⟨2272472055554400000,2299969646352000000⟩ 10=true :=
  by decide +kernel
theorem cert20_477 : verify mark20 true (-1) 420 ⟨5476118205600000,5423686128000000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_475 cert20_476
theorem cert20_478 : verify mark20 true (-1) 420 ⟨12913538400000,13069123200000⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_472 cert20_477
theorem cert20_479 : verify mark20 true (-1) 420 ⟨959131450819584000000,959043626311680000000⟩ 10=true :=
  by decide +kernel

end A256174Search
