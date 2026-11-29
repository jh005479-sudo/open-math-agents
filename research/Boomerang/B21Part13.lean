import research.Boomerang.B21Part12

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert21_480 : verify mark21 true (-1) 462 ⟨439230525047715374432363520,437262891847898560449933312⟩ 10=true :=
  by decide +kernel
theorem cert21_481 : verify mark21 true (-1) 462 ⟨436310127818626749569570304,440176981523576626727709696⟩ 9=true :=
  by decide +kernel
theorem cert21_482 : verify mark21 true (-1) 462 ⟨952764029271810880363008,946456475861252295346176⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_480 cert21_481
theorem cert21_483 : verify mark21 true (-1) 462 ⟨944389781843151819909888,954812636362419651565056⟩ 10=true :=
  by decide +kernel
theorem cert21_484 : verify mark21 true (-1) 462 ⟨2066694018100475436288,2048607090608771202048⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_482 cert21_483
theorem cert21_485 : verify mark21 true (-1) 462 ⟨942314219396087670139392,956861243453028422767104⟩ 10=true :=
  by decide +kernel
theorem cert21_486 : verify mark21 true (-1) 462 ⟨954817119323962037523072,944385347628669982742784⟩ 9=true :=
  by decide +kernel
theorem cert21_487 : verify mark21 true (-1) 462 ⟨2044124129066385244032,2071128232582312603392⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_485 cert21_486
theorem cert21_488 : verify mark21 true (-1) 462 ⟨4482961542385958016,4434214481837167104⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_484 cert21_487
theorem cert21_489 : verify mark21 true (-1) 462 ⟨9597866843803392,9724154565432384⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_479 cert21_488
theorem cert21_490 : verify mark21 true (-1) 462 ⟨438273690759618801388164864,438221801698442197643902464⟩ 10=true :=
  by decide +kernel
theorem cert21_491 : verify mark21 true (-1) 462 ⟨437271104246498632453787136,439222222797927117833281536⟩ 9=true :=
  by decide +kernel
theorem cert21_492 : verify mark21 true (-1) 462 ⟨950697451943565190115328,948532038308316445116672⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_490 cert21_491
theorem cert21_493 : verify mark21 true (-1) 462 ⟨946469807677161503144640,952750551593583191078784⟩ 10=true :=
  by decide +kernel
theorem cert21_494 : verify mark21 true (-1) 462 ⟨2062230631154941972032,2053099650018000963456⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_492 cert21_493
theorem cert21_495 : verify mark21 true (-1) 462 ⟨944398689168733755973632,954803651243601192042240⟩ 10=true :=
  by decide +kernel
theorem cert21_496 : verify mark21 true (-1) 462 ⟨952755024915162826023744,946465363738525100545152⟩ 9=true :=
  by decide +kernel
theorem cert21_497 : verify mark21 true (-1) 462 ⟨2048626328438366018496,2066674569791344571520⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_495 cert21_496
theorem cert21_498 : verify mark21 true (-1) 462 ⟨4473321579634944960,4443938636402599488⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_494 cert21_497
theorem cert21_499 : verify mark21 true (-1) 462 ⟨942318682783033203603648,956856750893619193005696⟩ 10=true :=
  by decide +kernel
theorem cert21_500 : verify mark21 true (-1) 462 ⟨954812617124590056748608,944389801291460950774656⟩ 9=true :=
  by decide +kernel
theorem cert21_501 : verify mark21 true (-1) 462 ⟨2044133769029136257088,2071118508427747171008⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_499 cert21_500
theorem cert21_502 : verify mark21 true (-1) 462 ⟨2066684273125748104752,2048616709523568610272⟩ 10=true :=
  by decide +kernel
theorem cert21_503 : verify mark21 true (-1) 462 ⟨4434235301999066256,4482940494432353184⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_501 cert21_502
theorem cert21_504 : verify mark21 true (-1) 462 ⟨9703334403533232,9618914797408224⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_498 cert21_503
theorem cert21_505 : verify mark21 true (-1) 462 ⟨20820161899152,21047953604832⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert21_489 cert21_504
theorem cert21_506 : verify mark21 true (-1) 462 ⟨437312705346628100044425216,439180711548985834837871616⟩ 10=true :=
  by decide +kernel
theorem cert21_507 : verify mark21 true (-1) 462 ⟨438232089659489333797526784,438263312947383480639312384⟩ 9=true :=
  by decide +kernel
theorem cert21_508 : verify mark21 true (-1) 462 ⟨948621889496501040344832,950607600755380594887168⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_506 cert21_507
theorem cert21_509 : verify mark21 true (-1) 462 ⟨948549852959480317244160,950679481705928271069696⟩ 10=true :=
  by decide +kernel
theorem cert21_510 : verify mark21 true (-1) 462 ⟨2057747795900277643008,2057592209427230724864⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_508 cert21_509
theorem cert21_511 : verify mark21 true (-1) 462 ⟨946483197837998103537408,952737073915355501794560⟩ 10=true :=
  by decide +kernel
theorem cert21_512 : verify mark21 true (-1) 462 ⟨950683945345449247791936,948545399296689349212288⟩ 9=true :=
  by decide +kernel
theorem cert21_513 : verify mark21 true (-1) 462 ⟨2053128569906254002624,2062201458691245674880⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_511 cert21_512
theorem cert21_514 : verify mark21 true (-1) 462 ⟨4463639520976722240,4453662790968031872⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_510 cert21_513
theorem cert21_515 : verify mark21 true (-1) 462 ⟨944407635390933953766912,954794666124782732519424⟩ 10=true :=
  by decide +kernel
theorem cert21_516 : verify mark21 true (-1) 462 ⟨952746020474322957265152,946474290512416167473664⟩ 9=true :=
  by decide +kernel
theorem cert21_517 : verify mark21 true (-1) 462 ⟨2048645650459775254272,2066655121482213706752⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_515 cert21_516
theorem cert21_518 : verify mark21 true (-1) 462 ⟨2062211141114370626688,2053118929943502989568⟩ 10=true :=
  by decide +kernel
theorem cert21_519 : verify mark21 true (-1) 462 ⟨4443980367843080064,4473279483727735296⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_517 cert21_518

end A256174Search
