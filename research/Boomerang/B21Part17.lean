import research.Boomerang.B21Part16

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert21_640 : verify mark21 true (-1) 462 ⟨98398608,98184240⟩ 17=true :=
  join (by decide +kernel) rfl rfl cert21_614 cert21_639
theorem cert21_641 : verify mark21 true (-1) 462 ⟨212520,213444⟩ 19=true :=
  join (by decide +kernel) rfl rfl cert21_573 cert21_640
theorem cert21_642 : verify mark21 true (-1) 462 ⟨434404842358291226215960320,442057441100616746419779072⟩ 10=true :=
  by decide +kernel
theorem cert21_643 : verify mark21 true (-1) 462 ⟨441115099809174348585882624,435361676646387799260158976⟩ 9=true :=
  by decide +kernel
theorem cert21_644 : verify mark21 true (-1) 462 ⟨942341291442397833896448,956834288096573044198656⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_642 cert21_643
theorem cert21_645 : verify mark21 true (-1) 462 ⟨954790105496291544731328,944412361330052753905536⟩ 10=true :=
  by decide +kernel
theorem cert21_646 : verify mark21 true (-1) 462 ⟨2044182600281499467328,2071069887654920009088⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_644 cert21_645
theorem cert21_647 : verify mark21 true (-1) 462 ⟨952736957225500716605952,946483431217707673914624⟩ 10=true :=
  by decide +kernel
theorem cert21_648 : verify mark21 true (-1) 462 ⟨944416795670822312701632,954785622661036880402304⟩ 9=true :=
  by decide +kernel
theorem cert21_649 : verify mark21 true (-1) 462 ⟨2066635546885361212992,2048665435536163796352⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_647 cert21_648
theorem cert21_650 : verify mark21 true (-1) 462 ⟨4434340769558796096,4482835254664329024⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_646 cert21_649
theorem cert21_651 : verify mark21 true (-1) 462 ⟨950674843284200559822528,948554501105362593923712⟩ 10=true :=
  by decide +kernel
theorem cert21_652 : verify mark21 true (-1) 462 ⟨946492319305460015161920,952727991554991387947904⟩ 9=true :=
  by decide +kernel
theorem cert21_653 : verify mark21 true (-1) 462 ⟨2062181799902578761792,2053148270790828125376⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_651 cert21_652
theorem cert21_654 : verify mark21 true (-1) 462 ⟨2048675054678752910256,2066625843778749385440⟩ 10=true :=
  by decide +kernel
theorem cert21_655 : verify mark21 true (-1) 462 ⟨4473216112075215120,4444043876170623648⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_653 cert21_654
theorem cert21_656 : verify mark21 true (-1) 462 ⟨9619142589113904,9703106611827552⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_650 cert21_655
theorem cert21_657 : verify mark21 true (-1) 462 ⟨948603763672391074381056,950625570993017513932800⟩ 10=true :=
  by decide +kernel
theorem cert21_658 : verify mark21 true (-1) 462 ⟨948567862346310941277312,950661394778436566835456⟩ 9=true :=
  by decide +kernel
theorem cert21_659 : verify mark21 true (-1) 462 ⟨2057708646706572655488,2057631106045492454400⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_657 cert21_658
theorem cert21_660 : verify mark21 true (-1) 462 ⟨2053167551080796880576,2062162393689355106688⟩ 10=true :=
  by decide +kernel
theorem cert21_661 : verify mark21 true (-1) 462 ⟨4463554964695573824,4453746982782451200⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_659 cert21_660
theorem cert21_662 : verify mark21 true (-1) 462 ⟨2048684715826132551552,2066616140672137557888⟩ 10=true :=
  by decide +kernel
theorem cert21_663 : verify mark21 true (-1) 462 ⟨2062172075929852249440,2053157910935812502976⟩ 9=true :=
  by decide +kernel
theorem cert21_664 : verify mark21 true (-1) 462 ⟨4444064742285308448,4473195109679951424⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_662 cert21_663
theorem cert21_665 : verify mark21 true (-1) 462 ⟨9682240497142752,9640144984377600⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_661 cert21_664
theorem cert21_666 : verify mark21 true (-1) 462 ⟨20866114684800,21002395263696⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_656 cert21_665
theorem cert21_667 : verify mark21 true (-1) 462 ⟨946523718390072260281536,952696640880672433941888⟩ 10=true :=
  by decide +kernel
theorem cert21_668 : verify mark21 true (-1) 462 ⟨950643424793375091047808,948585832331372417064960⟩ 9=true :=
  by decide +kernel
theorem cert21_669 : verify mark21 true (-1) 462 ⟨2053216087297342894080,2062113941300156783424⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_667 cert21_668
theorem cert21_670 : verify mark21 true (-1) 462 ⟨2057660089487631378288,2057679537386737172832⟩ 10=true :=
  by decide +kernel
theorem cert21_671 : verify mark21 true (-1) 462 ⟨4453851812525405136,4463450089394278752⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_669 cert21_670
theorem cert21_672 : verify mark21 true (-1) 462 ⟨2053186915380346690560,2062142987476131451584⟩ 10=true :=
  by decide +kernel
theorem cert21_673 : verify mark21 true (-1) 462 ⟨2057689198670200170768,2057650428340251736992⟩ 9=true :=
  by decide +kernel
theorem cert21_674 : verify mark21 true (-1) 462 ⟨4453788805931280816,4463512959905046432⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_672 cert21_673
theorem cert21_675 : verify mark21 true (-1) 462 ⟨9661283462997936,9661147379641296⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_671 cert21_674
theorem cert21_676 : verify mark21 true (-1) 462 ⟨2048694418978302720240,2066606437565525730336⟩ 10=true :=
  by decide +kernel
theorem cert21_677 : verify mark21 true (-1) 462 ⟨2062162351866206277072,2053167593085587407968⟩ 9=true :=
  by decide +kernel
theorem cert21_678 : verify mark21 true (-1) 462 ⟨4444085699319453264,4473174107284687728⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_676 cert21_677
theorem cert21_679 : verify mark21 true (-1) 462 ⟨4463533917037162044,4453767894356866008⟩ 10=true :=
  by decide +kernel

end A256174Search
