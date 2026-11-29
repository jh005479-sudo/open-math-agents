import research.Boomerang.B21Part20

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert21_800 : verify mark21 true (-1) 462 ⟨4453725524803776144,4463576377115907744⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_798 cert21_799
theorem cert21_801 : verify mark21 true (-1) 462 ⟨9661420729688112,9661010704617888⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_797 cert21_800
theorem cert21_802 : verify mark21 true (-1) 462 ⟨2048665056672998909376,2066635673173082841984⟩ 10=true :=
  by decide +kernel
theorem cert21_803 : verify mark21 true (-1) 462 ⟨2062191650891565916800,2053138294060819435008⟩ 9=true :=
  by decide +kernel
theorem cert21_804 : verify mark21 true (-1) 462 ⟨4444022281516925184,4473237387820525632⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_802 cert21_803
theorem cert21_805 : verify mark21 true (-1) 462 ⟨4463597334544497072,4453704613525194720⟩ 10=true :=
  by decide +kernel
theorem cert21_806 : verify mark21 true (-1) 462 ⟨9640053276028560,9682332008269536⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_804 cert21_805
theorem cert21_807 : verify mark21 true (-1) 462 ⟨20957428589328,20911278581424⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_801 cert21_806
theorem cert21_808 : verify mark21 true (-1) 462 ⟨2044153175242359912192,2071099060118616306240⟩ 10=true :=
  by decide +kernel
theorem cert21_809 : verify mark21 true (-1) 462 ⟨2066664782902943394864,2048636073640885055712⟩ 9=true :=
  by decide +kernel
theorem cert21_810 : verify mark21 true (-1) 462 ⟨4434277215672911376,4482898398525143520⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_808 cert21_809
theorem cert21_811 : verify mark21 true (-1) 462 ⟨4473279393202719792,4443980458959762336⟩ 10=true :=
  by decide +kernel
theorem cert21_812 : verify mark21 true (-1) 462 ⟨9619005322423728,9703243286850960⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_810 cert21_811
theorem cert21_813 : verify mark21 true (-1) 462 ⟨4463618382498101904,4453683702246613296⟩ 10=true :=
  by decide +kernel
theorem cert21_814 : verify mark21 true (-1) 462 ⟨4444001324777973420,4473258390511622712⟩ 9=true :=
  by decide +kernel
theorem cert21_815 : verify mark21 true (-1) 462 ⟨9682377468639876,9640008013520808⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_813 cert21_814
theorem cert21_816 : verify mark21 true (-1) 462 ⟨20865818211084,21002691097080⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_812 cert21_815
theorem cert21_817 : verify mark21 true (-1) 462 ⟨45460370340,45262507752⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_807 cert21_816
theorem cert21_818 : verify mark21 true (-1) 462 ⟨97970796,98611128⟩ 17=true :=
  join (by decide +kernel) rfl rfl cert21_792 cert21_817
theorem cert21_819 : verify mark21 true (-1) 462 ⟨944443809245917362235392,954758725649508894428160⟩ 10=true :=
  by decide +kernel
theorem cert21_820 : verify mark21 true (-1) 462 ⟨952710001869045338037504,946510386574163052483072⟩ 9=true :=
  by decide +kernel
theorem cert21_821 : verify mark21 true (-1) 462 ⟨2048723780463556390656,2066577328245690247680⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_819 cert21_820
theorem cert21_822 : verify mark21 true (-1) 462 ⟨2062133179129751599872,2053196891563655287296⟩ 10=true :=
  by decide +kernel
theorem cert21_823 : verify mark21 true (-1) 462 ⟨4444149115938647808,4473111100098896640⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_821 cert21_822
theorem cert21_824 : verify mark21 true (-1) 462 ⟨2057669665896496506624,2057670002663754183936⟩ 10=true :=
  by decide +kernel
theorem cert21_825 : verify mark21 true (-1) 462 ⟨2053206531890873029440,2062123497071093377152⟩ 9=true :=
  by decide +kernel
theorem cert21_826 : verify mark21 true (-1) 462 ⟨4463470772881154496,4453831174596870528⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_824 cert21_825
theorem cert21_827 : verify mark21 true (-1) 462 ⟨9640327217742144,9682058658222720⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_823 cert21_826
theorem cert21_828 : verify mark21 true (-1) 462 ⟨2053186788545924967936,2062143113763853080576⟩ 10=true :=
  by decide +kernel
theorem cert21_829 : verify mark21 true (-1) 462 ⟨2057689325231863513344,2057650301779180061184⟩ 9=true :=
  by decide +kernel
theorem cert21_830 : verify mark21 true (-1) 462 ⟨4453788531989567232,4463513233255093248⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_828 cert21_829
theorem cert21_831 : verify mark21 true (-1) 462 ⟨4453852086467118720,4463449816044231936⟩ 10=true :=
  by decide +kernel
theorem cert21_832 : verify mark21 true (-1) 462 ⟨9661146787974528,9661284054664704⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_830 cert21_831
theorem cert21_833 : verify mark21 true (-1) 462 ⟨20911870248192,20956836922560⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_827 cert21_832
theorem cert21_834 : verify mark21 true (-1) 462 ⟨2048684547078036983808,2066616224863951977216⟩ 10=true :=
  by decide +kernel
theorem cert21_835 : verify mark21 true (-1) 462 ⟨2062172160486527842368,2053157742369950299776⟩ 9=true :=
  by decide +kernel
theorem cert21_836 : verify mark21 true (-1) 462 ⟨4444064377424134848,4473195291913315968⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_834 cert21_835
theorem cert21_837 : verify mark21 true (-1) 462 ⟨4463555147717827392,4453746618315722112⟩ 10=true :=
  by decide +kernel
theorem cert21_838 : verify mark21 true (-1) 462 ⟨9640144195488576,9682240891587264⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_836 cert21_837
theorem cert21_839 : verify mark21 true (-1) 462 ⟨4453873089059604672,4463428859207309376⟩ 10=true :=
  by decide +kernel

end A256174Search
