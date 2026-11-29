import research.Boomerang.B21Part9

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert21_360 : verify mark21 false (1) 462 ⟨971412789410590197021120,965168063762314403908224⟩ 9=true :=
  by decide +kernel
theorem cert21_361 : verify mark21 false (1) 462 ⟨2089108363121892649152,2098103205730450875264⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_359 cert21_360
theorem cert21_362 : verify mark21 false (1) 462 ⟨4541348930152491072,4512049814267835840⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_358 cert21_361
theorem cert21_363 : verify mark21 false (1) 462 ⟨969350734024332502151232,967239114033276564213888⟩ 10=true :=
  by decide +kernel
theorem cert21_364 : verify mark21 false (1) 462 ⟨969332744212645430705472,967257142868416319111808⟩ 9=true :=
  by decide +kernel
theorem cert21_365 : verify mark21 false (1) 462 ⟨2093630179368866491584,2093591155916183039424⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_363 cert21_364
theorem cert21_366 : verify mark21 false (1) 462 ⟨2098113014350772440560,2089098596780303324832⟩ 10=true :=
  by decide +kernel
theorem cert21_367 : verify mark21 false (1) 462 ⟨4521858434589401136,4531582588563166752⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_365 cert21_366
theorem cert21_368 : verify mark21 false (1) 462 ⟨9808620321565296,9766341589324320⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_362 cert21_367
theorem cert21_369 : verify mark21 false (1) 462 ⟨971426276980991613847296,965154547019084824055808⟩ 10=true :=
  by decide +kernel
theorem cert21_370 : verify mark21 false (1) 462 ⟨967252679482017485741184,969337197874889698643712⟩ 9=true :=
  by decide +kernel
theorem cert21_371 : verify mark21 false (1) 462 ⟨2098132462932661685376,2089079106101915203584⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_369 cert21_370
theorem cert21_372 : verify mark21 false (1) 462 ⟨2093610730878291151296,2093610646685687842944⟩ 10=true :=
  by decide +kernel
theorem cert21_373 : verify mark21 false (1) 462 ⟨4531624776375947712,4521816246973842432⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_371 cert21_372
theorem cert21_374 : verify mark21 false (1) 462 ⟨2098122780692558987136,2089088830438714000512⟩ 10=true :=
  by decide +kernel
theorem cert21_375 : verify mark21 false (1) 462 ⟨2093620434212301093792,2093600943397237095360⟩ 9=true :=
  by decide +kernel
theorem cert21_376 : verify mark21 false (1) 462 ⟨4531603773587093280,4521837295321891776⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_374 cert21_375
theorem cert21_377 : verify mark21 false (1) 462 ⟨9787526613250848,9787481054055936⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_373 cert21_376
theorem cert21_378 : verify mark21 false (1) 462 ⟨21185023926528,21139267509360⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_368 cert21_377
theorem cert21_379 : verify mark21 false (1) 462 ⟨973492795838022189871680,963069980004893083897728⟩ 10=true :=
  by decide +kernel
theorem cert21_380 : verify mark21 false (1) 462 ⟨965172595218706362128256,971408228781734542503936⟩ 9=true :=
  by decide +kernel
theorem cert21_381 : verify mark21 false (1) 462 ⟨2102615213813278230528,2084567056287647367744⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_379 cert21_380
theorem cert21_382 : verify mark21 false (1) 462 ⟨2089108405127274843312,2098103163907893712416⟩ 10=true :=
  by decide +kernel
theorem cert21_383 : verify mark21 false (1) 462 ⟨4541348839627475568,4512049905384518112⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_381 cert21_382
theorem cert21_384 : verify mark21 false (1) 462 ⟨2093630221283329225728,2093591114002509194304⟩ 10=true :=
  by decide +kernel
theorem cert21_385 : verify mark21 false (1) 462 ⟨2098112972528018909232,2089098638785488296736⟩ 9=true :=
  by decide +kernel
theorem cert21_386 : verify mark21 false (1) 462 ⟨4521858525509714928,4531582497840928992⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_384 cert21_385
theorem cert21_387 : verify mark21 false (1) 462 ⟨9808620125196816,9766341786546576⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_383 cert21_386
theorem cert21_388 : verify mark21 false (1) 462 ⟨2098132504755810514992,2089079064097124676192⟩ 10=true :=
  by decide +kernel
theorem cert21_389 : verify mark21 false (1) 462 ⟨2093610688964223715440,2093610688599756132576⟩ 9=true :=
  by decide +kernel
theorem cert21_390 : verify mark21 false (1) 462 ⟨4531624867099039248,4521816156054382416⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_388 cert21_389
theorem cert21_391 : verify mark21 false (1) 462 ⟨4531603682864429556,4521837386241778680⟩ 10=true :=
  by decide +kernel
theorem cert21_392 : verify mark21 false (1) 462 ⟨9787526810047140,9787480857260568⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_390 cert21_391
theorem cert21_393 : verify mark21 false (1) 462 ⟨21185023500564,21139267936248⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_387 cert21_392
theorem cert21_394 : verify mark21 false (1) 462 ⟨45755991204,45755990280⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert21_378 cert21_393
theorem cert21_395 : verify mark21 false (1) 462 ⟨99038940,98824572⟩ 18=true :=
  join (by decide +kernel) rfl rfl cert21_353 cert21_394
theorem cert21_396 : verify mark21 false (1) 462 ⟨451663180046104905395725824,443977336364151084957487872⟩ 10=true :=
  by decide +kernel
theorem cert21_397 : verify mark21 false (1) 462 ⟨444952882230256181915977536,450702190140554794822224768⟩ 9=true :=
  by decide +kernel
theorem cert21_398 : verify mark21 false (1) 462 ⟨975545866105096958489664,960989905550110573501056⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_396 cert21_397
theorem cert21_399 : verify mark21 false (1) 462 ⟨963096974384254445824704,973465801374469013525376⟩ 10=true :=
  by decide +kernel

end A256174Search
