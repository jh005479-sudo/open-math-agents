import research.Boomerang.B21Part14

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert21_560 : verify mark21 true (-1) 462 ⟨2066664782902943394864,2048636073640885055712⟩ 10=true :=
  by decide +kernel
theorem cert21_561 : verify mark21 true (-1) 462 ⟨4434277215672911376,4482898398525143520⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_559 cert21_560
theorem cert21_562 : verify mark21 true (-1) 462 ⟨2062211099200696781568,2053118972039410199232⟩ 10=true :=
  by decide +kernel
theorem cert21_563 : verify mark21 true (-1) 462 ⟨2048645692646207479440,2066655079659656543904⟩ 9=true :=
  by decide +kernel
theorem cert21_564 : verify mark21 true (-1) 462 ⟨4473279393202719792,4443980458959762336⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_562 cert21_563
theorem cert21_565 : verify mark21 true (-1) 462 ⟨9619005322423728,9703243286850960⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_561 cert21_564
theorem cert21_566 : verify mark21 true (-1) 462 ⟨2057738009011876466352,2057601870437935342752⟩ 10=true :=
  by decide +kernel
theorem cert21_567 : verify mark21 true (-1) 462 ⟨2053138252055437240848,2062191692714123079648⟩ 9=true :=
  by decide +kernel
theorem cert21_568 : verify mark21 true (-1) 462 ⟨4463618382498101904,4453683702246613296⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_566 cert21_567
theorem cert21_569 : verify mark21 true (-1) 462 ⟨4444001324777973420,4473258390511622712⟩ 10=true :=
  by decide +kernel
theorem cert21_570 : verify mark21 true (-1) 462 ⟨9682377468639876,9640008013520808⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_568 cert21_569
theorem cert21_571 : verify mark21 true (-1) 462 ⟨20865818211084,21002691097080⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_565 cert21_570
theorem cert21_572 : verify mark21 true (-1) 462 ⟨45460370340,45262507752⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert21_556 cert21_571
theorem cert21_573 : verify mark21 true (-1) 462 ⟨97970796,98611128⟩ 18=true :=
  join (by decide +kernel) rfl rfl cert21_531 cert21_572
theorem cert21_574 : verify mark21 true (-1) 462 ⟨435378281145964312458322944,441098531250073109225809920⟩ 10=true :=
  by decide +kernel
theorem cert21_575 : verify mark21 true (-1) 462 ⟨440154087440827191863574528,436333039871613821352751104⟩ 9=true :=
  by decide +kernel
theorem cert21_576 : verify mark21 true (-1) 462 ⟨944443809245917362235392,954758725649508894428160⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_574 cert21_575
theorem cert21_577 : verify mark21 true (-1) 462 ⟨952710001869045338037504,946510386574163052483072⟩ 10=true :=
  by decide +kernel
theorem cert21_578 : verify mark21 true (-1) 462 ⟨2048723780463556390656,2066577328245690247680⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_576 cert21_577
theorem cert21_579 : verify mark21 true (-1) 462 ⟨950652331866381583853568,948576963902408742730752⟩ 10=true :=
  by decide +kernel
theorem cert21_580 : verify mark21 true (-1) 462 ⟨946514830723278991130880,952705528757945239140864⟩ 9=true :=
  by decide +kernel
theorem cert21_581 : verify mark21 true (-1) 462 ⟨2062133179129751599872,2053196891563655287296⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_579 cert21_580
theorem cert21_582 : verify mark21 true (-1) 462 ⟨4444149115938647808,4473111100098896640⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_578 cert21_581
theorem cert21_583 : verify mark21 true (-1) 462 ⟨948585715641517631876352,950643541230654432978432⟩ 10=true :=
  by decide +kernel
theorem cert21_584 : verify mark21 true (-1) 462 ⟨948585871564757936471808,950643385644181386060288⟩ 9=true :=
  by decide +kernel
theorem cert21_585 : verify mark21 true (-1) 462 ⟨2057669665896496506624,2057670002663754183936⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_583 cert21_584
theorem cert21_586 : verify mark21 true (-1) 462 ⟨2053206531890873029440,2062123497071093377152⟩ 10=true :=
  by decide +kernel
theorem cert21_587 : verify mark21 true (-1) 462 ⟨4463470772881154496,4453831174596870528⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_585 cert21_586
theorem cert21_588 : verify mark21 true (-1) 462 ⟨9640327217742144,9682058658222720⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_582 cert21_587
theorem cert21_589 : verify mark21 true (-1) 462 ⟨946510153194453482105856,952710118558900123226112⟩ 10=true :=
  by decide +kernel
theorem cert21_590 : verify mark21 true (-1) 462 ⟨950656931770354198258176,948572296308217335186432⟩ 9=true :=
  by decide +kernel
theorem cert21_591 : verify mark21 true (-1) 462 ⟨2053186788545924967936,2062143113763853080576⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_589 cert21_590
theorem cert21_592 : verify mark21 true (-1) 462 ⟨2057689325231863513344,2057650301779180061184⟩ 10=true :=
  by decide +kernel
theorem cert21_593 : verify mark21 true (-1) 462 ⟨4453788531989567232,4463513233255093248⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_591 cert21_592
theorem cert21_594 : verify mark21 true (-1) 462 ⟨2053216214131764616704,2062113815012435154432⟩ 10=true :=
  by decide +kernel
theorem cert21_595 : verify mark21 true (-1) 462 ⟨2057659962925968035712,2057679663947808848640⟩ 9=true :=
  by decide +kernel
theorem cert21_596 : verify mark21 true (-1) 462 ⟨4453852086467118720,4463449816044231936⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_594 cert21_595
theorem cert21_597 : verify mark21 true (-1) 462 ⟨9661146787974528,9661284054664704⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_593 cert21_596
theorem cert21_598 : verify mark21 true (-1) 462 ⟨20911870248192,20956836922560⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_588 cert21_597
theorem cert21_599 : verify mark21 true (-1) 462 ⟨944425644525189134542080,954776695887145813473792⟩ 10=true :=
  by decide +kernel

end A256174Search
