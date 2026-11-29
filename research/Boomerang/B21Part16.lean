import research.Boomerang.B21Part15

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert21_600 : verify mark21 true (-1) 462 ⟨952728011340067776489984,946492260750053086519296⟩ 9=true :=
  by decide +kernel
theorem cert21_601 : verify mark21 true (-1) 462 ⟨2048684547078036983808,2066616224863951977216⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_599 cert21_600
theorem cert21_602 : verify mark21 true (-1) 462 ⟨2062172160486527842368,2053157742369950299776⟩ 10=true :=
  by decide +kernel
theorem cert21_603 : verify mark21 true (-1) 462 ⟨4444064377424134848,4473195291913315968⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_601 cert21_602
theorem cert21_604 : verify mark21 true (-1) 462 ⟨2057708731627320532992,2057630937661863615744⟩ 10=true :=
  by decide +kernel
theorem cert21_605 : verify mark21 true (-1) 462 ⟨2053167382514145788352,2062162478245636255104⟩ 9=true :=
  by decide +kernel
theorem cert21_606 : verify mark21 true (-1) 462 ⟨4463555147717827392,4453746618315722112⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_604 cert21_605
theorem cert21_607 : verify mark21 true (-1) 462 ⟨9640144195488576,9682240891587264⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_603 cert21_606
theorem cert21_608 : verify mark21 true (-1) 462 ⟨2053225938286330049088,2062104132953776931712⟩ 10=true :=
  by decide +kernel
theorem cert21_609 : verify mark21 true (-1) 462 ⟨2057650259864717327040,2057689367145537358464⟩ 9=true :=
  by decide +kernel
theorem cert21_610 : verify mark21 true (-1) 462 ⟨4453873089059604672,4463428859207309376⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_608 cert21_609
theorem cert21_611 : verify mark21 true (-1) 462 ⟨4453767529790672016,4463534190486460320⟩ 10=true :=
  by decide +kernel
theorem cert21_612 : verify mark21 true (-1) 462 ⟨9661329416637360,9661101426855648⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_610 cert21_611
theorem cert21_613 : verify mark21 true (-1) 462 ⟨20911474949904,20957231367072⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_607 cert21_612
theorem cert21_614 : verify mark21 true (-1) 462 ⟨45361972656,45361118880⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert21_598 cert21_613
theorem cert21_615 : verify mark21 true (-1) 462 ⟨942332189633724589185024,956843273215391503721472⟩ 10=true :=
  by decide +kernel
theorem cert21_616 : verify mark21 true (-1) 462 ⟨954799110273898671167232,944403278969688640058880⟩ 9=true :=
  by decide +kernel
theorem cert21_617 : verify mark21 true (-1) 462 ⟨2044162941492832554240,2071089335964050873856⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_615 cert21_616
theorem cert21_618 : verify mark21 true (-1) 462 ⟨2066655037654866016512,2048645818843404092928⟩ 10=true :=
  by decide +kernel
theorem cert21_619 : verify mark21 true (-1) 462 ⟨4434298309184857344,4482877350571538688⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_617 cert21_618
theorem cert21_620 : verify mark21 true (-1) 462 ⟨2062201332950224139520,2053128696193975631616⟩ 10=true :=
  by decide +kernel
theorem cert21_621 : verify mark21 true (-1) 462 ⟨2048655437894284857792,2066645334457137506688⟩ 9=true :=
  by decide +kernel
theorem cert21_622 : verify mark21 true (-1) 462 ⟨4473258299690773824,4444001506913367168⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_620 cert21_621
theorem cert21_623 : verify mark21 true (-1) 462 ⟨9619050880764864,9703197728509824⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_619 cert21_622
theorem cert21_624 : verify mark21 true (-1) 462 ⟨2057728221850125242880,2057611573544547170304⟩ 10=true :=
  by decide +kernel
theorem cert21_625 : verify mark21 true (-1) 462 ⟨2053147976300922133248,2062181926554767119872⟩ 9=true :=
  by decide +kernel
theorem cert21_626 : verify mark21 true (-1) 462 ⟨4463597243625037056,4453704704641876992⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_624 cert21_625
theorem cert21_627 : verify mark21 true (-1) 462 ⟨4444022372829975936,4473237297098287872⟩ 10=true :=
  by decide +kernel
theorem cert21_628 : verify mark21 true (-1) 462 ⟨9682331811901056,9640053473250816⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_626 cert21_627
theorem cert21_629 : verify mark21 true (-1) 462 ⟨20865916608768,21002592485952⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_623 cert21_628
theorem cert21_630 : verify mark21 true (-1) 462 ⟨2053235704354569326592,2062094450895118708992⟩ 10=true :=
  by decide +kernel
theorem cert21_631 : verify mark21 true (-1) 462 ⟨2057640556712744380608,2057699112256939713408⟩ 9=true :=
  by decide +kernel
theorem cert21_632 : verify mark21 true (-1) 462 ⟨4453894182374328384,4463407902370386816⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_630 cert21_631
theorem cert21_633 : verify mark21 true (-1) 462 ⟨4453746527395408320,4463555238440065152⟩ 10=true :=
  by decide +kernel
theorem cert21_634 : verify mark21 true (-1) 462 ⟨9661374974978496,9661056065736768⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_632 cert21_633
theorem cert21_635 : verify mark21 true (-1) 462 ⟨4444043329666898496,4473216294505801920⟩ 10=true :=
  by decide +kernel
theorem cert21_636 : verify mark21 true (-1) 462 ⟨4463576195769830832,4453725616018642656⟩ 9=true :=
  by decide +kernel
theorem cert21_637 : verify mark21 true (-1) 462 ⟨9640098735971088,9682286351744160⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_635 cert21_636
theorem cert21_638 : verify mark21 true (-1) 462 ⟨20957329765680,20911376765664⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_634 cert21_637
theorem cert21_639 : verify mark21 true (-1) 462 ⟨45262720272,45460156896⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_629 cert21_638

end A256174Search
