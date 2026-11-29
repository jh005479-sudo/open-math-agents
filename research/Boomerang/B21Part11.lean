import research.Boomerang.B21Part10

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert21_400 : verify mark21 false (1) 462 ⟨2107068834143872323648,2080064730627944964288⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_398 cert21_399
theorem cert21_401 : verify mark21 false (1) 462 ⟨965195038609174820551104,971385736643841068561088⟩ 10=true :=
  by decide +kernel
theorem cert21_402 : verify mark21 false (1) 462 ⟨973470352384273195610928,963092472079642697026080⟩ 9=true :=
  by decide +kernel
theorem cert21_403 : verify mark21 false (1) 462 ⟨2084615740432127049840,2102566529532123525024⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_401 cert21_402
theorem cert21_404 : verify mark21 false (1) 462 ⟨4551009804182085552,4502304611748798624⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_400 cert21_403
theorem cert21_405 : verify mark21 false (1) 462 ⟨967284098224871697680256,969305671913213123596800⟩ 10=true :=
  by decide +kernel
theorem cert21_406 : verify mark21 false (1) 462 ⟨971394819172953277975488,965186033999951322953856⟩ 9=true :=
  by decide +kernel
theorem cert21_407 : verify mark21 false (1) 462 ⟨2089147259740154378688,2098064224920374726400⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_405 cert21_406
theorem cert21_408 : verify mark21 false (1) 462 ⟨2102576359109084790624,2084605995184049671488⟩ 10=true :=
  by decide +kernel
theorem cert21_409 : verify mark21 false (1) 462 ⟨4512134188710064224,4541264556104707200⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_407 cert21_408
theorem cert21_410 : verify mark21 false (1) 462 ⟨9829576961265600,9745248077378352⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_404 cert21_409
theorem cert21_411 : verify mark21 false (1) 462 ⟨969364153231345077212160,967225607182585178632512⟩ 10=true :=
  by decide +kernel
theorem cert21_412 : verify mark21 false (1) 462 ⟨969319266471137205583344,967270591311036451284384⟩ 9=true :=
  by decide +kernel
theorem cert21_413 : verify mark21 false (1) 462 ⟨2093659288552026950832,2093561920308625927776⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_411 cert21_412
theorem cert21_414 : verify mark21 false (1) 462 ⟨2098083841887076143408,2089127769243999621984⟩ 10=true :=
  by decide +kernel
theorem cert21_415 : verify mark21 false (1) 462 ⟨4521921578450215632,4531519308027328848⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_413 cert21_414
theorem cert21_416 : verify mark21 false (1) 462 ⟨2102586146498824942032,2084596249935972293136⟩ 10=true :=
  by decide +kernel
theorem cert21_417 : verify mark21 false (1) 462 ⟨2089137535722560443428,2098074033403725434904⟩ 9=true :=
  by decide +kernel
theorem cert21_418 : verify mark21 false (1) 462 ⟨4541285786588150292,4512113095099507128⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_416 cert21_417
theorem cert21_419 : verify mark21 false (1) 462 ⟨9766478560821444,9808483350708504⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_415 cert21_418
theorem cert21_420 : verify mark21 false (1) 462 ⟨21230483443092,21093610557096⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_410 cert21_419
theorem cert21_421 : verify mark21 false (1) 462 ⟨971435203628594959146816,965145542451957233668224⟩ 10=true :=
  by decide +kernel
theorem cert21_422 : verify mark21 false (1) 462 ⟨967243694278824978434496,969346144012898082017664⟩ 9=true :=
  by decide +kernel
theorem cert21_423 : verify mark21 false (1) 462 ⟨2098151826867744766272,2089059615696877129152⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_421 cert21_422
theorem cert21_424 : verify mark21 false (1) 462 ⟨2093591282477846382000,2093630052807794815776⟩ 10=true :=
  by decide +kernel
theorem cert21_425 : verify mark21 false (1) 462 ⟨4531666780969252848,4521774059949950496⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_423 cert21_424
theorem cert21_426 : verify mark21 false (1) 462 ⟨2098103374479335332032,2089108278747844865280⟩ 10=true :=
  by decide +kernel
theorem cert21_427 : verify mark21 false (1) 462 ⟨2093639840425524748896,2093581495088106230592⟩ 9=true :=
  by decide +kernel
theorem cert21_428 : verify mark21 false (1) 462 ⟨4531561677679883616,4521879391229101440⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_426 cert21_427
theorem cert21_429 : verify mark21 false (1) 462 ⟨9787617729933120,9787389740151408⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_425 cert21_428
theorem cert21_430 : verify mark21 false (1) 462 ⟨2102595891701343979248,2084586504687894914784⟩ 10=true :=
  by decide +kernel
theorem cert21_431 : verify mark21 false (1) 462 ⟨2089127811613652176752,2098083799699855029216⟩ 9=true :=
  by decide +kernel
theorem cert21_432 : verify mark21 false (1) 462 ⟨4541306925757261968,4512092001488950032⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_430 cert21_431
theorem cert21_433 : verify mark21 false (1) 462 ⟨4521900530694260868,4531540492853606232⟩ 10=true :=
  by decide +kernel
theorem cert21_434 : verify mark21 false (1) 462 ⟨9808529205310836,9766432903655736⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_432 cert21_433
theorem cert21_435 : verify mark21 false (1) 462 ⟨21139465159428,21184826277384⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_429 cert21_434
theorem cert21_436 : verify mark21 false (1) 462 ⟨45854602332,45657165708⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert21_420 cert21_435
theorem cert21_437 : verify mark21 false (1) 462 ⟨973497249416621343484224,963065477721329288703936⟩ 10=true :=
  by decide +kernel
theorem cert21_438 : verify mark21 false (1) 462 ⟨965168102596016596528944,971412692105536215153696⟩ 9=true :=
  by decide +kernel
theorem cert21_439 : verify mark21 false (1) 462 ⟨2102624874687307825008,2084557311085128330528⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_437 cert21_438

end A256174Search
