import research.Boomerang.B21Part22

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert21_880 : verify mark21 true (-1) 462 ⟨9661283462997936,9661147379641296⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_878 cert21_879
theorem cert21_881 : verify mark21 true (-1) 462 ⟨4444085699319453264,4473174107284687728⟩ 10=true :=
  by decide +kernel
theorem cert21_882 : verify mark21 true (-1) 462 ⟨4463533917037162044,4453767894356866008⟩ 9=true :=
  by decide +kernel
theorem cert21_883 : verify mark21 true (-1) 462 ⟨9640190247525684,9682195037412744⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_881 cert21_882
theorem cert21_884 : verify mark21 true (-1) 462 ⟨20957132115612,20911574414808⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_880 cert21_883
theorem cert21_885 : verify mark21 true (-1) 462 ⟨45263148084,45459730008⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_875 cert21_884
theorem cert21_886 : verify mark21 true (-1) 462 ⟨2048704121674889477568,2066596776554821112448⟩ 10=true :=
  by decide +kernel
theorem cert21_887 : verify mark21 true (-1) 462 ⟨2062152669899256403392,2053177274870895583872⟩ 9=true :=
  by decide +kernel
theorem cert21_888 : verify mark21 true (-1) 462 ⟨4444106655564709056,4473153196006106304⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_886 cert21_887
theorem cert21_889 : verify mark21 true (-1) 462 ⟨4463512960496713200,4453788805339614048⟩ 10=true :=
  by decide +kernel
theorem cert21_890 : verify mark21 true (-1) 462 ⟨9640235509393104,9682149774904992⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_888 cert21_889
theorem cert21_891 : verify mark21 true (-1) 462 ⟨4453830810919030464,4463470955114519040⟩ 10=true :=
  by decide +kernel
theorem cert21_892 : verify mark21 true (-1) 462 ⟨4453809717011786208,4463492003462568384⟩ 9=true :=
  by decide +kernel
theorem cert21_893 : verify mark21 true (-1) 462 ⟨9661238102732832,9661192543537920⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_891 cert21_892
theorem cert21_894 : verify mark21 true (-1) 462 ⟨20911672172160,20957034144816⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_890 cert21_893
theorem cert21_895 : verify mark21 true (-1) 462 ⟨4444106747273058096,4473153104889424032⟩ 10=true :=
  by decide +kernel
theorem cert21_896 : verify mark21 true (-1) 462 ⟨4463512869181954896,4453788896850740832⟩ 9=true :=
  by decide +kernel
theorem cert21_897 : verify mark21 true (-1) 462 ⟨9640235707469136,9682149577682736⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_895 cert21_896
theorem cert21_898 : verify mark21 true (-1) 462 ⟨9661237905082764,9661192741187064⟩ 10=true :=
  by decide +kernel
theorem cert21_899 : verify mark21 true (-1) 462 ⟨20911672599972,20957033717928⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_897 cert21_898
theorem cert21_900 : verify mark21 true (-1) 462 ⟨45361544844,45361545768⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_894 cert21_899
theorem cert21_901 : verify mark21 true (-1) 462 ⟨98185164,98397684⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert21_885 cert21_900
theorem cert21_902 : verify mark21 true (-1) 462 ⟨2044172749839212405952,2071079611809485441472⟩ 10=true :=
  by decide +kernel
theorem cert21_903 : verify mark21 true (-1) 462 ⟨2066645292315671955888,2048655606141830339808⟩ 9=true :=
  by decide +kernel
theorem cert21_904 : verify mark21 true (-1) 462 ⟨4434319493813485584,4482856302617933856⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_902 cert21_903
theorem cert21_905 : verify mark21 true (-1) 462 ⟨4473237205981605600,4444022645983654272⟩ 10=true :=
  by decide +kernel
theorem cert21_906 : verify mark21 true (-1) 462 ⟨9619096636328256,9703152170168688⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_904 cert21_905
theorem cert21_907 : verify mark21 true (-1) 462 ⟨4463576104357527696,4453725798153822960⟩ 10=true :=
  by decide +kernel
theorem cert21_908 : verify mark21 true (-1) 462 ⟨4444043511999087612,4473216203487730776⟩ 9=true :=
  by decide +kernel
theorem cert21_909 : verify mark21 true (-1) 462 ⟨9682286154735348,9640099130203080⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_907 cert21_908
theorem cert21_910 : verify mark21 true (-1) 462 ⟨20866015433340,21002493874824⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_906 cert21_909
theorem cert21_911 : verify mark21 true (-1) 462 ⟨4453872997745700144,4463428950323991648⟩ 10=true :=
  by decide +kernel
theorem cert21_912 : verify mark21 true (-1) 462 ⟨4453767621104576544,4463534099369778048⟩ 9=true :=
  by decide +kernel
theorem cert21_913 : verify mark21 true (-1) 462 ⟨9661329219415104,9661101624077904⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_911 cert21_912
theorem cert21_914 : verify mark21 true (-1) 462 ⟨9640144393136796,9682240694791896⟩ 10=true :=
  by decide +kernel
theorem cert21_915 : verify mark21 true (-1) 462 ⟨20957230941108,20911475376792⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_913 cert21_914
theorem cert21_916 : verify mark21 true (-1) 462 ⟨45262933716,45459943452⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_910 cert21_915
theorem cert21_917 : verify mark21 true (-1) 462 ⟨4444127886146122944,4473132102494160336⟩ 10=true :=
  by decide +kernel
theorem cert21_918 : verify mark21 true (-1) 462 ⟨4463491821129952380,4453809990264075672⟩ 9=true :=
  by decide +kernel
theorem cert21_919 : verify mark21 true (-1) 462 ⟨9640281364207956,9682104117952728⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_917 cert21_918

end A256174Search
