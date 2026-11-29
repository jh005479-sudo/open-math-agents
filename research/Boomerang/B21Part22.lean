import research.Boomerang.B21Part21

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert21_840 : verify mark21 true (-1) 462 ⟨4453767529790672016,4463534190486460320⟩ 9=true :=
  by decide +kernel
theorem cert21_841 : verify mark21 true (-1) 462 ⟨9661329416637360,9661101426855648⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_839 cert21_840
theorem cert21_842 : verify mark21 true (-1) 462 ⟨20911474949904,20957231367072⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_838 cert21_841
theorem cert21_843 : verify mark21 true (-1) 462 ⟨45361972656,45361118880⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_833 cert21_842
theorem cert21_844 : verify mark21 true (-1) 462 ⟨2044162941492832554240,2071089335964050873856⟩ 10=true :=
  by decide +kernel
theorem cert21_845 : verify mark21 true (-1) 462 ⟨2066655037654866016512,2048645818843404092928⟩ 9=true :=
  by decide +kernel
theorem cert21_846 : verify mark21 true (-1) 462 ⟨4434298309184857344,4482877350571538688⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_844 cert21_845
theorem cert21_847 : verify mark21 true (-1) 462 ⟨4473258299690773824,4444001506913367168⟩ 10=true :=
  by decide +kernel
theorem cert21_848 : verify mark21 true (-1) 462 ⟨9619050880764864,9703197728509824⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_846 cert21_847
theorem cert21_849 : verify mark21 true (-1) 462 ⟨4463597243625037056,4453704704641876992⟩ 10=true :=
  by decide +kernel
theorem cert21_850 : verify mark21 true (-1) 462 ⟨4444022372829975936,4473237297098287872⟩ 9=true :=
  by decide +kernel
theorem cert21_851 : verify mark21 true (-1) 462 ⟨9682331811901056,9640053473250816⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_849 cert21_850
theorem cert21_852 : verify mark21 true (-1) 462 ⟨20865916608768,21002592485952⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_848 cert21_851
theorem cert21_853 : verify mark21 true (-1) 462 ⟨4453894182374328384,4463407902370386816⟩ 10=true :=
  by decide +kernel
theorem cert21_854 : verify mark21 true (-1) 462 ⟨4453746527395408320,4463555238440065152⟩ 9=true :=
  by decide +kernel
theorem cert21_855 : verify mark21 true (-1) 462 ⟨9661374974978496,9661056065736768⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_853 cert21_854
theorem cert21_856 : verify mark21 true (-1) 462 ⟨9640098735971088,9682286351744160⟩ 10=true :=
  by decide +kernel
theorem cert21_857 : verify mark21 true (-1) 462 ⟨20957329765680,20911376765664⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_855 cert21_856
theorem cert21_858 : verify mark21 true (-1) 462 ⟨45262720272,45460156896⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_852 cert21_857
theorem cert21_859 : verify mark21 true (-1) 462 ⟨98398608,98184240⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert21_843 cert21_858
theorem cert21_860 : verify mark21 true (-1) 462 ⟨212520,213444⟩ 18=true :=
  join (by decide +kernel) rfl rfl cert21_818 cert21_859
theorem cert21_861 : verify mark21 true (-1) 462 ⟨942341291442397833896448,956834288096573044198656⟩ 10=true :=
  by decide +kernel
theorem cert21_862 : verify mark21 true (-1) 462 ⟨954790105496291544731328,944412361330052753905536⟩ 9=true :=
  by decide +kernel
theorem cert21_863 : verify mark21 true (-1) 462 ⟨2044182600281499467328,2071069887654920009088⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_861 cert21_862
theorem cert21_864 : verify mark21 true (-1) 462 ⟨2066635546885361212992,2048665435536163796352⟩ 10=true :=
  by decide +kernel
theorem cert21_865 : verify mark21 true (-1) 462 ⟨4434340769558796096,4482835254664329024⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_863 cert21_864
theorem cert21_866 : verify mark21 true (-1) 462 ⟨2062181799902578761792,2053148270790828125376⟩ 10=true :=
  by decide +kernel
theorem cert21_867 : verify mark21 true (-1) 462 ⟨2048675054678752910256,2066625843778749385440⟩ 9=true :=
  by decide +kernel
theorem cert21_868 : verify mark21 true (-1) 462 ⟨4473216112075215120,4444043876170623648⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_866 cert21_867
theorem cert21_869 : verify mark21 true (-1) 462 ⟨9619142589113904,9703106611827552⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_865 cert21_868
theorem cert21_870 : verify mark21 true (-1) 462 ⟨2057708646706572655488,2057631106045492454400⟩ 10=true :=
  by decide +kernel
theorem cert21_871 : verify mark21 true (-1) 462 ⟨2053167551080796880576,2062162393689355106688⟩ 9=true :=
  by decide +kernel
theorem cert21_872 : verify mark21 true (-1) 462 ⟨4463554964695573824,4453746982782451200⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_870 cert21_871
theorem cert21_873 : verify mark21 true (-1) 462 ⟨4444064742285308448,4473195109679951424⟩ 10=true :=
  by decide +kernel
theorem cert21_874 : verify mark21 true (-1) 462 ⟨9682240497142752,9640144984377600⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_872 cert21_873
theorem cert21_875 : verify mark21 true (-1) 462 ⟨20866114684800,21002395263696⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_869 cert21_874
theorem cert21_876 : verify mark21 true (-1) 462 ⟨2053216087297342894080,2062113941300156783424⟩ 10=true :=
  by decide +kernel
theorem cert21_877 : verify mark21 true (-1) 462 ⟨2057660089487631378288,2057679537386737172832⟩ 9=true :=
  by decide +kernel
theorem cert21_878 : verify mark21 true (-1) 462 ⟨4453851812525405136,4463450089394278752⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_876 cert21_877
theorem cert21_879 : verify mark21 true (-1) 462 ⟨4453788805931280816,4463512959905046432⟩ 10=true :=
  by decide +kernel

end A256174Search
