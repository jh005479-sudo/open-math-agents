import research.Boomerang.B20Part10

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert20_400 : verify mark20 true (-1) 420 ⟨2272537556755200000,2299904300736000000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_398 cert20_399
theorem cert20_401 : verify mark20 true (-1) 420 ⟨961403779270368000000,956765678137920000000⟩ 10=true :=
  by decide +kernel
theorem cert20_402 : verify mark20 true (-1) 420 ⟨954471197678896800000,963681792789744000000⟩ 9=true :=
  by decide +kernel
theorem cert20_403 : verify mark20 true (-1) 420 ⟨2294480459023200000,2278013519376000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_401 cert20_402
theorem cert20_404 : verify mark20 true (-1) 420 ⟨5423841712800000,5475962620800000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_400 cert20_403
theorem cert20_405 : verify mark20 true (-1) 420 ⟨959109337863129600000,959065582438656000000⟩ 10=true :=
  by decide +kernel
theorem cert20_406 : verify mark20 true (-1) 420 ⟨956776551897358080000,961392827345126400000⟩ 9=true :=
  by decide +kernel
theorem cert20_407 : verify mark20 true (-1) 420 ⟨2289030541297920000,2283489481996800000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_405 cert20_406
theorem cert20_408 : verify mark20 true (-1) 420 ⟨2278026464327712000,2294467421016960000⟩ 10=true :=
  by decide +kernel
theorem cert20_409 : verify mark20 true (-1) 420 ⟨5463017669088000,5436879719040000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_407 cert20_408
theorem cert20_410 : verify mark20 true (-1) 420 ⟨12944951712000,13038006240000⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_404 cert20_409
theorem cert20_411 : verify mark20 true (-1) 420 ⟨956803944530649600000,961365486739392000000⟩ 10=true :=
  by decide +kernel
theorem cert20_412 : verify mark20 true (-1) 420 ⟨959081932191831840000,959092909975267200000⟩ 9=true :=
  by decide +kernel
theorem cert20_413 : verify mark20 true (-1) 420 ⟨2283554547560160000,2288965444617600000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_411 cert20_412
theorem cert20_414 : verify mark20 true (-1) 420 ⟨2283515433985968000,2289004465285440000⟩ 10=true :=
  by decide +kernel
theorem cert20_415 : verify mark20 true (-1) 420 ⟨5450010631632000,5449917725280000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_413 cert20_414
theorem cert20_416 : verify mark20 true (-1) 420 ⟨2278039471365168000,2294454383010720000⟩ 10=true :=
  by decide +kernel
theorem cert20_417 : verify mark20 true (-1) 420 ⟨2289017472396454800,2283502457991384000⟩ 9=true :=
  by decide +kernel
theorem cert20_418 : verify mark20 true (-1) 420 ⟨5436910614265200,5462986626216000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_416 cert20_417
theorem cert20_419 : verify mark20 true (-1) 420 ⟨13007111014800,12975994584000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_415 cert20_418
theorem cert20_420 : verify mark20 true (-1) 420 ⟨30895225200,31042872000⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert20_410 cert20_419
theorem cert20_421 : verify mark20 true (-1) 420 ⟨954487599272928000000,963665391040128000000⟩ 10=true :=
  by decide +kernel
theorem cert20_422 : verify mark20 true (-1) 420 ⟨961387338562318080000,956782040680166400000⟩ 9=true :=
  by decide +kernel
theorem cert20_423 : verify mark20 true (-1) 420 ⟨2278052477809920000,2294441407238400000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_421 cert20_422
theorem cert20_424 : verify mark20 true (-1) 420 ⟨2289004465729968000,2283515433541440000⟩ 10=true :=
  by decide +kernel
theorem cert20_425 : verify mark20 true (-1) 420 ⟨5436941508432000,5462955731520000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_423 cert20_424
theorem cert20_426 : verify mark20 true (-1) 420 ⟨2283541510146624000,2288978389272960000⟩ 10=true :=
  by decide +kernel
theorem cert20_427 : verify mark20 true (-1) 420 ⟨2283528409609406400,2288991458692512000⟩ 9=true :=
  by decide +kernel
theorem cert20_428 : verify mark20 true (-1) 420 ⟨5449979663553600,5449948545888000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_426 cert20_427
theorem cert20_429 : verify mark20 true (-1) 420 ⟨12976067966400,13007037456000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_425 cert20_428
theorem cert20_430 : verify mark20 true (-1) 420 ⟨2278052540488368000,2294441345004480000⟩ 10=true :=
  by decide +kernel
theorem cert20_431 : verify mark20 true (-1) 420 ⟨2289004403347166400,2283515496071712000⟩ 9=true :=
  by decide +kernel
theorem cert20_432 : verify mark20 true (-1) 420 ⟨5436941657313600,5462955583344000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_430 cert20_431
theorem cert20_433 : verify mark20 true (-1) 420 ⟨5449979515023960,5449948694416800⟩ 10=true :=
  by decide +kernel
theorem cert20_434 : verify mark20 true (-1) 420 ⟨12976068320040,13007037103200⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_432 cert20_433
theorem cert20_435 : verify mark20 true (-1) 420 ⟨30969135960,30969136800⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_429 cert20_434
theorem cert20_436 : verify mark20 true (-1) 420 ⟨73736040,73911600⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert20_420 cert20_435
theorem cert20_437 : verify mark20 true (-1) 420 ⟨952160302089964800000,965965295340864000000⟩ 10=true :=
  by decide +kernel
theorem cert20_438 : verify mark20 true (-1) 420 ⟨963692771008816800000,954460219459824000000⟩ 9=true :=
  by decide +kernel
theorem cert20_439 : verify mark20 true (-1) 420 ⟨2272524332047200000,2299917369859200000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_437 cert20_438

end A256174Search
