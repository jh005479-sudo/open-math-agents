import research.Boomerang.B21Part2

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert21_80 : verify mark21 false (1) 462 ⟨2098054669149438132672,2089156815146624243328⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_78 cert21_79
theorem cert21_81 : verify mark21 false (1) 462 ⟨4521984448369316544,4531456027491490944⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_75 cert21_80
theorem cert21_82 : verify mark21 false (1) 462 ⟨450704378016987089716030464,444950775151824171199850496⟩ 10=true :=
  by decide +kernel
theorem cert21_83 : verify mark21 false (1) 462 ⟨445924241128233422391158784,449741281101074050384429056⟩ 9=true :=
  by decide +kernel
theorem cert21_84 : verify mark21 false (1) 462 ⟨973465976409251191308288,963096915913039331601408⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_82 cert21_83
theorem cert21_85 : verify mark21 false (1) 462 ⟨965199472949944379347200,971381351050132058555904⟩ 10=true :=
  by decide +kernel
theorem cert21_86 : verify mark21 false (1) 462 ⟨2102557036905047745792,2084625359119132752384⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_84 cert21_85
theorem cert21_87 : verify mark21 false (1) 462 ⟨967293005634645448163328,969296725691012925803520⟩ 10=true :=
  by decide +kernel
theorem cert21_88 : verify mark21 false (1) 462 ⟨971385892272774489417984,965194960773842389882368⟩ 9=true :=
  by decide +kernel
theorem cert21_89 : verify mark21 false (1) 462 ⟨2089166581761563614464,2098044860803058280960⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_87 cert21_88
theorem cert21_90 : verify mark21 false (1) 462 ⟨4541222642430862080,4512176101989464832⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_86 cert21_89
theorem cert21_91 : verify mark21 false (1) 462 ⟨9766614939371136,9808346379851712⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_81 cert21_90
theorem cert21_92 : verify mark21 false (1) 462 ⟨451657007269476623703551232,443983563051492277406799360⟩ 10=true :=
  by decide +kernel
theorem cert21_93 : verify mark21 false (1) 462 ⟨444959095527436537764896256,450696003886248285440765952⟩ 9=true :=
  by decide +kernel
theorem cert21_94 : verify mark21 false (1) 462 ⟨975532475944260358096896,961003383228338262785280⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_92 cert21_93
theorem cert21_95 : verify mark21 false (1) 462 ⟨963110423016306160440768,973452382041168716835456⟩ 10=true :=
  by decide +kernel
theorem cert21_96 : verify mark21 false (1) 462 ⟨2107039787967897655488,2080093903091641261440⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_94 cert21_95
theorem cert21_97 : verify mark21 false (1) 462 ⟨965208458068762838870016,971372288138077075574016⟩ 10=true :=
  by decide +kernel
theorem cert21_98 : verify mark21 false (1) 462 ⟨973456932987965713129920,963105920648550550827648⟩ 9=true :=
  by decide +kernel
theorem cert21_99 : verify mark21 false (1) 462 ⟨2084644849888637555904,2102537420212288042368⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_97 cert21_98
theorem cert21_100 : verify mark21 false (1) 462 ⟨4550946796996294464,4502367755609613120⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_96 cert21_99
theorem cert21_101 : verify mark21 false (1) 462 ⟨967297488385708298073024,969292194234985434312576⟩ 10=true :=
  by decide +kernel
theorem cert21_102 : verify mark21 false (1) 462 ⟨971381370540901563359424,965199453333251619643776⟩ 9=true :=
  by decide +kernel
theorem cert21_103 : verify mark21 false (1) 462 ⟨2089176305916129046848,2098035052456678429248⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_101 cert21_102
theorem cert21_104 : verify mark21 false (1) 462 ⟨2102547249652574284560,2084635104503885154144⟩ 10=true :=
  by decide +kernel
theorem cert21_105 : verify mark21 false (1) 462 ⟨4512197195895855312,4541201412243892704⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_103 cert21_104
theorem cert21_106 : verify mark21 false (1) 462 ⟨9829440286242192,9745384752401760⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_100 cert21_105
theorem cert21_107 : verify mark21 false (1) 462 ⟨21093906390480,21230186969376⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert21_91 cert21_106
theorem cert21_108 : verify mark21 false (1) 462 ⟨45952785648,45558341136⟩ 18=true :=
  join (by decide +kernel) rfl rfl cert21_66 cert21_107
theorem cert21_109 : verify mark21 false (1) 462 ⟨208240698783458427591116924928,206002603192289578380392924160⟩ 10=true :=
  by decide +kernel
theorem cert21_110 : verify mark21 false (1) 462 ⟨206452375499005932571509636864,207794805702955636295921269248⟩ 9=true :=
  by decide +kernel
theorem cert21_111 : verify mark21 false (1) 462 ⟨449772306716354191116712704,445893080502791295195655680⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_109 cert21_110
theorem cert21_112 : verify mark21 false (1) 462 ⟨446864524594086683423953152,448807170178469361473432064⟩ 10=true :=
  by decide +kernel
theorem cert21_113 : verify mark21 false (1) 462 ⟨971444091295388228297472,965136537884829643280640⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_111 cert21_112
theorem cert21_114 : verify mark21 false (1) 462 ⟨447831790605131487974141184,447842033640584531830151424⟩ 10=true :=
  by decide +kernel
theorem cert21_115 : verify mark21 false (1) 462 ⟨448809268349575790253495360,446862435553961391584898432⟩ 9=true :=
  by decide +kernel
theorem cert21_116 : verify mark21 false (1) 462 ⟨967234708991258423343936,969355051170096389242752⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_114 cert21_115
theorem cert21_117 : verify mark21 false (1) 462 ⟨2098171106428780063296,2089040125291839054720⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_113 cert21_116
theorem cert21_118 : verify mark21 false (1) 462 ⟨448794878535925708846219776,446876897102699702186870784⟩ 10=true :=
  by decide +kernel
theorem cert21_119 : verify mark21 false (1) 462 ⟨447846220939333643538160896,447827612524880904296031744⟩ 9=true :=
  by decide +kernel

end A256174Search
