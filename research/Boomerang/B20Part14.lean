import research.Boomerang.B20Part13

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert20_520 : verify mark20 true (-1) 420 ⟨2272511169573120000,2299930438982400000⟩ 10=true :=
  by decide +kernel
theorem cert20_521 : verify mark20 true (-1) 420 ⟨2294506659948048000,2277987194427840000⟩ 9=true :=
  by decide +kernel
theorem cert20_522 : verify mark20 true (-1) 420 ⟨5423779034352000,5476024854720000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_520 cert20_521
theorem cert20_523 : verify mark20 true (-1) 420 ⟨5463080051889600,5436817188768000⟩ 10=true :=
  by decide +kernel
theorem cert20_524 : verify mark20 true (-1) 420 ⟨12944802830400,13038154416000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_522 cert20_523
theorem cert20_525 : verify mark20 true (-1) 420 ⟨5450073162609600,5449855343184000⟩ 10=true :=
  by decide +kernel
theorem cert20_526 : verify mark20 true (-1) 420 ⟨5436848083639560,5463049008664800⟩ 9=true :=
  by decide +kernel
theorem cert20_527 : verify mark20 true (-1) 420 ⟨13007259544440,12975846055200⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_525 cert20_526
theorem cert20_528 : verify mark20 true (-1) 420 ⟨30894871560,31043224800⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_524 cert20_527
theorem cert20_529 : verify mark20 true (-1) 420 ⟨73912440,73735200⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert20_519 cert20_528
theorem cert20_530 : verify mark20 true (-1) 420 ⟨175560,176400⟩ 17=true :=
  join (by decide +kernel) rfl rfl cert20_504 cert20_529
theorem cert20_531 : verify mark20 true (-1) 420 ⟨952165869536448000000,965959806309120000000⟩ 10=true :=
  by decide +kernel
theorem cert20_532 : verify mark20 true (-1) 420 ⟨963687268752364800000,954465773837184000000⟩ 9=true :=
  by decide +kernel
theorem cert20_533 : verify mark20 true (-1) 420 ⟨2272537556755200000,2299904300736000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_531 cert20_532
theorem cert20_534 : verify mark20 true (-1) 420 ⟨2294480459023200000,2278013519376000000⟩ 10=true :=
  by decide +kernel
theorem cert20_535 : verify mark20 true (-1) 420 ⟨5423841712800000,5475962620800000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_533 cert20_534
theorem cert20_536 : verify mark20 true (-1) 420 ⟨2289030541297920000,2283489481996800000⟩ 10=true :=
  by decide +kernel
theorem cert20_537 : verify mark20 true (-1) 420 ⟨2278026464327712000,2294467421016960000⟩ 9=true :=
  by decide +kernel
theorem cert20_538 : verify mark20 true (-1) 420 ⟨5463017669088000,5436879719040000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_536 cert20_537
theorem cert20_539 : verify mark20 true (-1) 420 ⟨12944951712000,13038006240000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_535 cert20_538
theorem cert20_540 : verify mark20 true (-1) 420 ⟨2283554547560160000,2288965444617600000⟩ 10=true :=
  by decide +kernel
theorem cert20_541 : verify mark20 true (-1) 420 ⟨2283515433985968000,2289004465285440000⟩ 9=true :=
  by decide +kernel
theorem cert20_542 : verify mark20 true (-1) 420 ⟨5450010631632000,5449917725280000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_540 cert20_541
theorem cert20_543 : verify mark20 true (-1) 420 ⟨5436910614265200,5462986626216000⟩ 10=true :=
  by decide +kernel
theorem cert20_544 : verify mark20 true (-1) 420 ⟨13007111014800,12975994584000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_542 cert20_543
theorem cert20_545 : verify mark20 true (-1) 420 ⟨30895225200,31042872000⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_539 cert20_544
theorem cert20_546 : verify mark20 true (-1) 420 ⟨2278052477809920000,2294441407238400000⟩ 10=true :=
  by decide +kernel
theorem cert20_547 : verify mark20 true (-1) 420 ⟨2289004465729968000,2283515433541440000⟩ 9=true :=
  by decide +kernel
theorem cert20_548 : verify mark20 true (-1) 420 ⟨5436941508432000,5462955731520000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_546 cert20_547
theorem cert20_549 : verify mark20 true (-1) 420 ⟨5449979663553600,5449948545888000⟩ 10=true :=
  by decide +kernel
theorem cert20_550 : verify mark20 true (-1) 420 ⟨12976067966400,13007037456000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_548 cert20_549
theorem cert20_551 : verify mark20 true (-1) 420 ⟨5436941657313600,5462955583344000⟩ 10=true :=
  by decide +kernel
theorem cert20_552 : verify mark20 true (-1) 420 ⟨5449979515023960,5449948694416800⟩ 9=true :=
  by decide +kernel
theorem cert20_553 : verify mark20 true (-1) 420 ⟨12976068320040,13007037103200⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_551 cert20_552
theorem cert20_554 : verify mark20 true (-1) 420 ⟨30969135960,30969136800⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_550 cert20_553
theorem cert20_555 : verify mark20 true (-1) 420 ⟨73736040,73911600⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert20_545 cert20_554
theorem cert20_556 : verify mark20 true (-1) 420 ⟨2272524332047200000,2299917369859200000⟩ 10=true :=
  by decide +kernel
theorem cert20_557 : verify mark20 true (-1) 420 ⟨2294493559559712000,2278000325784960000⟩ 9=true :=
  by decide +kernel
theorem cert20_558 : verify mark20 true (-1) 420 ⟨5423810299488000,5475993737760000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_556 cert20_557
theorem cert20_559 : verify mark20 true (-1) 420 ⟨5463048860665200,5436848379816000⟩ 10=true :=
  by decide +kernel

end A256174Search
