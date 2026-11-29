import research.Boomerang.B20Part2

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert20_80 : verify mark20 false (1) 420 ⟨2327388946878240000,2321978049820800000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_78 cert20_79
theorem cert20_81 : verify mark20 false (1) 420 ⟨5528519166240000,5528239113600000⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_75 cert20_80
theorem cert20_82 : verify mark20 false (1) 420 ⟨413467815130384896000000,408621746608750080000000⟩ 10=true :=
  by decide +kernel
theorem cert20_83 : verify mark20 false (1) 420 ⟨409603877337821241600000,412494906209887872000000⟩ 9=true :=
  by decide +kernel
theorem cert20_84 : verify mark20 false (1) 420 ⟨982130729071161600000,972908920497024000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_82 cert20_83
theorem cert20_85 : verify mark20 false (1) 420 ⟨975241811638120320000,979814279260454400000⟩ 10=true :=
  by decide +kernel
theorem cert20_86 : verify mark20 false (1) 420 ⟨2332891141096320000,2316449810707200000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_84 cert20_85
theorem cert20_87 : verify mark20 false (1) 420 ⟨977563672065832320000,977497829449747200000⟩ 10=true :=
  by decide +kernel
theorem cert20_88 : verify mark20 false (1) 420 ⟨979819820631369648000,975236296281428160000⟩ 9=true :=
  by decide +kernel
theorem cert20_89 : verify mark20 false (1) 420 ⟨2321991181622448000,2327375784404160000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_87 cert20_88
theorem cert20_90 : verify mark20 false (1) 420 ⟨5541370915248000,5515356692160000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_86 cert20_89
theorem cert20_91 : verify mark20 false (1) 420 ⟨13131801648000,13162474080000⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert20_81 cert20_90
theorem cert20_92 : verify mark20 false (1) 420 ⟨414429114748743360000000,407646565229111040000000⟩ 10=true :=
  by decide +kernel
theorem cert20_93 : verify mark20 false (1) 420 ⟨408630990295036454400000,413458527688674048000000⟩ 9=true :=
  by decide +kernel
theorem cert20_94 : verify mark20 false (1) 420 ⟨984425065925414400000,970587060069312000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_92 cert20_93
theorem cert20_95 : verify mark20 false (1) 420 ⟨972925427079678240000,982114144353820800000⟩ 10=true :=
  by decide +kernel
theorem cert20_96 : verify mark20 false (1) 420 ⟨2338367010366240000,2310921571593600000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_94 cert20_95
theorem cert20_97 : verify mark20 false (1) 420 ⟨975252789701608320000,979803222782227200000⟩ 10=true :=
  by decide +kernel
theorem cert20_98 : verify mark20 false (1) 420 ⟨982119698793859248000,972919924885460160000⟩ 9=true :=
  by decide +kernel
theorem cert20_99 : verify mark20 false (1) 420 ⟨2316476011632048000,2332864816148160000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_97 cert20_98
theorem cert20_100 : verify mark20 false (1) 420 ⟨5554440038448000,5502194218080000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_96 cert20_99
theorem cert20_101 : verify mark20 false (1) 420 ⟨977569147935102240000,977492301210633600000⟩ 10=true :=
  by decide +kernel
theorem cert20_102 : verify mark20 false (1) 420 ⟨979814305461379248000,975241785313172160000⟩ 9=true :=
  by decide +kernel
theorem cert20_103 : verify mark20 false (1) 420 ⟨2322004250745648000,2327362621930080000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_101 cert20_102
theorem cert20_104 : verify mark20 false (1) 420 ⟨2332878009813817200,2316462911169624000⟩ 10=true :=
  by decide +kernel
theorem cert20_105 : verify mark20 false (1) 420 ⟨5515387883737200,5541339576024000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_103 cert20_104
theorem cert20_106 : verify mark20 false (1) 420 ⟨13193665657200,13100462424000⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_100 cert20_105
theorem cert20_107 : verify mark20 false (1) 420 ⟨31191577200,31339224000⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert20_91 cert20_106
theorem cert20_108 : verify mark20 false (1) 420 ⟨74617200,74088000⟩ 18=true :=
  join (by decide +kernel) rfl rfl cert20_66 cert20_107
theorem cert20_109 : verify mark20 false (1) 420 ⟨174070844530768281600000000,171615323984477184000000000⟩ 10=true :=
  by decide +kernel
theorem cert20_110 : verify mark20 false (1) 420 ⟨172028805500230801920000000,173662236616519526400000000⟩ 9=true :=
  by decide +kernel
theorem cert20_111 : verify mark20 false (1) 420 ⟨413481515753617920000000,408607914248755200000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_109 cert20_110
theorem cert20_112 : verify mark20 false (1) 420 ⟨409590077676772608000000,412508639767311360000000⟩ 10=true :=
  by decide +kernel
theorem cert20_113 : verify mark20 false (1) 420 ⟨982163428017408000000,972875986306560000000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_111 cert20_112
theorem cert20_114 : verify mark20 false (1) 420 ⟨410567608361998080000000,411535763781004800000000⟩ 10=true :=
  by decide +kernel
theorem cert20_115 : verify mark20 false (1) 420 ⟨412510972736493792000000,409587761305376640000000⟩ 9=true :=
  by decide +kernel
theorem cert20_116 : verify mark20 false (1) 420 ⟨975208955488992000000,979847056621440000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_114 cert20_115
theorem cert20_117 : verify mark20 false (1) 420 ⟨2332969182432000000,2316371395968000000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_113 cert20_116
theorem cert20_118 : verify mark20 false (1) 420 ⟨411540506304431616000000,410562887794698240000000⟩ 10=true :=
  by decide +kernel
theorem cert20_119 : verify mark20 false (1) 420 ⟨411540418689029683200000,410562975619206144000000⟩ 9=true :=
  by decide +kernel

end A256174Search
