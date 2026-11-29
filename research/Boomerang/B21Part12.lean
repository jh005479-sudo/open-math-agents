import research.Boomerang.B21Part11

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert21_440 : verify mark21 false (1) 462 ⟨2089098680881395506400,2098112845875435252864⟩ 10=true :=
  by decide +kernel
theorem cert21_441 : verify mark21 false (1) 462 ⟨4541369796267175872,4512028811872572144⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_439 cert21_440
theorem cert21_442 : verify mark21 false (1) 462 ⟨2093620518085403493648,2093600817063562680720⟩ 10=true :=
  by decide +kernel
theorem cert21_443 : verify mark21 false (1) 462 ⟨2098122654541019966244,2089088914585265912088⟩ 9=true :=
  by decide +kernel
theorem cert21_444 : verify mark21 false (1) 462 ⟨4521837477457285524,4531603500137581560⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_442 cert21_443
theorem cert21_445 : verify mark21 false (1) 462 ⟨9808665584713380,9766296129594312⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_441 cert21_444
theorem cert21_446 : verify mark21 false (1) 462 ⟨2098122822697152292272,2089088788251690108576⟩ 10=true :=
  by decide +kernel
theorem cert21_447 : verify mark21 false (1) 462 ⟨2093620392116393884128,2093600985493144305024⟩ 9=true :=
  by decide +kernel
theorem cert21_448 : verify mark21 false (1) 462 ⟨4531603864703775552,4521837204007987248⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_446 cert21_447
theorem cert21_449 : verify mark21 false (1) 462 ⟨4531624685259693252,4521816338288173848⟩ 10=true :=
  by decide +kernel
theorem cert21_450 : verify mark21 false (1) 462 ⟨9787481251706004,9787526415601704⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_448 cert21_449
theorem cert21_451 : verify mark21 false (1) 462 ⟨21185122111692,21139169111676⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_445 cert21_450
theorem cert21_452 : verify mark21 false (1) 462 ⟨2102605594716641902272,2084576759439817536432⟩ 10=true :=
  by decide +kernel
theorem cert21_453 : verify mark21 false (1) 462 ⟨2089118087413429578660,2098093523808763509336⟩ 9=true :=
  by decide +kernel
theorem cert21_454 : verify mark21 false (1) 462 ⟨4541327973612042228,4512070907878392936⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_452 cert21_453
theorem cert21_455 : verify mark21 false (1) 462 ⟨4521879482740656036,4531561586365552200⟩ 10=true :=
  by decide +kernel
theorem cert21_456 : verify mark21 false (1) 462 ⟨9808574862263100,9766387246490028⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_454 cert21_455
theorem cert21_457 : verify mark21 false (1) 462 ⟨4531645778870250348,4521795199119062172⟩ 10=true :=
  by decide +kernel
theorem cert21_458 : verify mark21 false (1) 462 ⟨4531582771290868063,4521858343374321642⟩ 9=true :=
  by decide +kernel
theorem cert21_459 : verify mark21 false (1) 462 ⟨9787572171805891,9787435495928706⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_457 cert21_458
theorem cert21_460 : verify mark21 false (1) 462 ⟨21184925315863,21139366334394⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_456 cert21_459
theorem cert21_461 : verify mark21 false (1) 462 ⟨45756204187,45755777298⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_451 cert21_460
theorem cert21_462 : verify mark21 false (1) 462 ⟨99038479,98825034⟩ 17=true :=
  join (by decide +kernel) rfl rfl cert21_436 cert21_461
theorem cert21_463 : verify mark21 false (1) 462 ⟨213907,213906⟩ 19=true :=
  join (by decide +kernel) rfl rfl cert21_395 cert21_462
theorem forward21 : verify mark21 false (1) 462 ⟨463,462⟩ 21=true :=
  join (by decide +kernel) rfl rfl cert21_286 cert21_463
theorem cert21_465 : verify mark21 true (-1) 462 ⟨199800374278973333009800449024,204673554139436097229551679488⟩ 10=true :=
  by decide +kernel
theorem cert21_466 : verify mark21 true (-1) 462 ⟨204240126886990373217877622784,200243390629924493393414197248⟩ 9=true :=
  by decide +kernel
theorem cert21_467 : verify mark21 true (-1) 462 ⟨433427252445724011674056704,443016350951160383613748224⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_465 cert21_466
theorem cert21_468 : verify mark21 true (-1) 462 ⟨442076121162640323767713536,434386162296267648868025856⟩ 10=true :=
  by decide +kernel
theorem cert21_469 : verify mark21 true (-1) 462 ⟨940229788520059846034688,958909850543637193969152⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_467 cert21_468
theorem cert21_470 : verify mark21 true (-1) 462 ⟨441131740249226135622137856,435345072146811286061995008⟩ 10=true :=
  by decide +kernel
theorem cert21_471 : verify mark21 true (-1) 462 ⟨434388201918239439179705088,442074045600193259617943040⟩ 9=true :=
  by decide +kernel
theorem cert21_472 : verify mark21 true (-1) 462 ⟨956870228571846882289920,942305350967123995805184⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_470 cert21_471
theorem cert21_473 : verify mark21 true (-1) 462 ⟨2039621971790311679232,2075562447064149770496⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_469 cert21_472
theorem cert21_474 : verify mark21 true (-1) 462 ⟨440183208210917819177021184,436303981997354923255964160⟩ 10=true :=
  by decide +kernel
theorem cert21_475 : verify mark21 true (-1) 462 ⟨435349160375873685144876288,441127589124332007322596864⟩ 9=true :=
  by decide +kernel
theorem cert21_476 : verify mark21 true (-1) 462 ⟨954821621481238111087872,944380913414188145575680⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_474 cert21_475
theorem cert21_477 : verify mark21 true (-1) 462 ⟨942309775457451267539904,956865736012437652528512⟩ 10=true :=
  by decide +kernel
theorem cert21_478 : verify mark21 true (-1) 462 ⟨2071137956736878035776,2044114531199541440640⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_476 cert21_477
theorem cert21_479 : verify mark21 true (-1) 462 ⟨4424490327271734720,4492559409229761408⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_473 cert21_478

end A256174Search
