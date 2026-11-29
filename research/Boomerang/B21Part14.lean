import research.Boomerang.B21Part13

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert21_520 : verify mark21 true (-1) 462 ⟨9682423124951808,9639962751013056⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_514 cert21_519
theorem cert21_521 : verify mark21 true (-1) 462 ⟨942323165618287867932672,956852258334209963244288⟩ 10=true :=
  by decide +kernel
theorem cert21_522 : verify mark21 true (-1) 462 ⟨954808114883122168764480,944394274402561049671296⟩ 9=true :=
  by decide +kernel
theorem cert21_523 : verify mark21 true (-1) 462 ⟨2044143451087794479808,2071108784273181738624⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_521 cert21_522
theorem cert21_524 : verify mark21 true (-1) 462 ⟨2066674528059904090944,2048626370534273228160⟩ 10=true :=
  by decide +kernel
theorem cert21_525 : verify mark21 true (-1) 462 ⟨4434256213277647680,4482919446478748352⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_523 cert21_524
theorem cert21_526 : verify mark21 true (-1) 462 ⟨2062220865268936059072,2053109289980751976512⟩ 10=true :=
  by decide +kernel
theorem cert21_527 : verify mark21 true (-1) 462 ⟨2048635989494234533008,2066664824771058898848⟩ 9=true :=
  by decide +kernel
theorem cert21_528 : verify mark21 true (-1) 462 ⟨4473300486517443504,4443959502122839776⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_526 cert21_527
theorem cert21_529 : verify mark21 true (-1) 462 ⟨9618959961304848,9703288845192096⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_525 cert21_528
theorem cert21_530 : verify mark21 true (-1) 462 ⟨21002789708208,20865720240288⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_520 cert21_529
theorem cert21_531 : verify mark21 true (-1) 462 ⟨45163896624,45558341136⟩ 17=true :=
  join (by decide +kernel) rfl rfl cert21_505 cert21_530
theorem cert21_532 : verify mark21 true (-1) 462 ⟨436347568808743270401144576,440139621399529472031840768⟩ 10=true :=
  by decide +kernel
theorem cert21_533 : verify mark21 true (-1) 462 ⟨439193084057598853600789248,437300251971945715145802240⟩ 9=true :=
  by decide +kernel
theorem cert21_534 : verify mark21 true (-1) 462 ⟨946537341930618431051520,952683163202444744657664⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_532 cert21_533
theorem cert21_535 : verify mark21 true (-1) 462 ⟨950629917690108262208448,948599426699454891537792⟩ 10=true :=
  by decide +kernel
theorem cert21_536 : verify mark21 true (-1) 462 ⟨2053245512336482449216,2062084768836460486272⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_534 cert21_535
theorem cert21_537 : verify mark21 true (-1) 462 ⟨948567745403880712830720,950661511468291352024064⟩ 10=true :=
  by decide +kernel
theorem cert21_538 : verify mark21 true (-1) 462 ⟨948603880614821302827648,950625454303162728744192⟩ 9=true :=
  by decide +kernel
theorem cert21_539 : verify mark21 true (-1) 462 ⟨2057630853470049196416,2057708899282015913472⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_537 cert21_538
theorem cert21_540 : verify mark21 true (-1) 462 ⟨4453915366411289856,4463386945533464256⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_536 cert21_539
theorem cert21_541 : verify mark21 true (-1) 462 ⟨946496646343762096524480,952723596237127812510336⟩ 10=true :=
  by decide +kernel
theorem cert21_542 : verify mark21 true (-1) 462 ⟨950670438621045583839552,948558818629989645902208⟩ 9=true :=
  by decide +kernel
theorem cert21_543 : verify mark21 true (-1) 462 ⟨2053157616082228670784,2062172286227549377728⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_541 cert21_542
theorem cert21_544 : verify mark21 true (-1) 462 ⟨2057718560702745601584,2057621192459344578528⟩ 10=true :=
  by decide +kernel
theorem cert21_545 : verify mark21 true (-1) 462 ⟨4453725524803776144,4463576377115907744⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_543 cert21_544
theorem cert21_546 : verify mark21 true (-1) 462 ⟨9661420729688112,9661010704617888⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_540 cert21_545
theorem cert21_547 : verify mark21 true (-1) 462 ⟨944416620509752413289728,954785681005964272996608⟩ 10=true :=
  by decide +kernel
theorem cert21_548 : verify mark21 true (-1) 462 ⟨952737015949291274087232,946483256182925496131712⟩ 9=true :=
  by decide +kernel
theorem cert21_549 : verify mark21 true (-1) 462 ⟨2048665056672998909376,2066635673173082841984⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_547 cert21_548
theorem cert21_550 : verify mark21 true (-1) 462 ⟨2062191650891565916800,2053138294060819435008⟩ 10=true :=
  by decide +kernel
theorem cert21_551 : verify mark21 true (-1) 462 ⟨4444022281516925184,4473237387820525632⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_549 cert21_550
theorem cert21_552 : verify mark21 true (-1) 462 ⟨2057728263946032452544,2057611531448639960640⟩ 10=true :=
  by decide +kernel
theorem cert21_553 : verify mark21 true (-1) 462 ⟨2053147934114095463568,2062181968559557647264⟩ 9=true :=
  by decide +kernel
theorem cert21_554 : verify mark21 true (-1) 462 ⟨4463597334544497072,4453704613525194720⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_552 cert21_553
theorem cert21_555 : verify mark21 true (-1) 462 ⟨9640053276028560,9682332008269536⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_551 cert21_554
theorem cert21_556 : verify mark21 true (-1) 462 ⟨20957428589328,20911278581424⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_546 cert21_555
theorem cert21_557 : verify mark21 true (-1) 462 ⟨942327667901851663126464,956847765774800733482880⟩ 10=true :=
  by decide +kernel
theorem cert21_558 : verify mark21 true (-1) 462 ⟨954803612599558373570688,944398766961970279432704⟩ 9=true :=
  by decide +kernel
theorem cert21_559 : verify mark21 true (-1) 462 ⟨2044153175242359912192,2071099060118616306240⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_557 cert21_558

end A256174Search
