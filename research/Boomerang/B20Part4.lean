import research.Boomerang.B20Part3

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert20_120 : verify mark20 false (1) 420 ⟨977530894331443200000,977530685225472000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_118 cert20_119
theorem cert20_121 : verify mark20 false (1) 420 ⟨979852598178612480000,975203440319001600000⟩ 10=true :=
  by decide +kernel
theorem cert20_122 : verify mark20 false (1) 420 ⟨2321912953140480000,2327454012441600000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_120 cert20_121
theorem cert20_123 : verify mark20 false (1) 420 ⟨5541557172480000,5515169990400000⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_117 cert20_122
theorem cert20_124 : verify mark20 false (1) 420 ⟨412508771504073216000000,409590011808391680000000⟩ 10=true :=
  by decide +kernel
theorem cert20_125 : verify mark20 false (1) 420 ⟨410569853611225593600000,411533557190243712000000⟩ 9=true :=
  by decide +kernel
theorem cert20_126 : verify mark20 false (1) 420 ⟨979841802833913600000,975214313829504000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_124 cert20_125
theorem cert20_127 : verify mark20 false (1) 420 ⟨977541742077102720000,977519863991462400000⟩ 10=true :=
  by decide +kernel
theorem cert20_128 : verify mark20 false (1) 420 ⟨2327428247598720000,2321938842451200000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_126 cert20_127
theorem cert20_129 : verify mark20 false (1) 420 ⟨979858113473070720000,975197925149011200000⟩ 10=true :=
  by decide +kernel
theorem cert20_130 : verify mark20 false (1) 420 ⟨977525392324371408000,977536213651287360000⟩ 9=true :=
  by decide +kernel
theorem cert20_131 : verify mark20 false (1) 420 ⟨2327467175360208000,2321899821783360000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_129 cert20_130
theorem cert20_132 : verify mark20 false (1) 420 ⟨5528332909008000,5528425815360000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_128 cert20_131
theorem cert20_133 : verify mark20 false (1) 420 ⟨13162918608000,13131357120000⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert20_123 cert20_132
theorem cert20_134 : verify mark20 false (1) 420 ⟨413472403960922880000000,408617135822085120000000⟩ 10=true :=
  by decide +kernel
theorem cert20_135 : verify mark20 false (1) 420 ⟨409599277503081523200000,412499506018489344000000⟩ 9=true :=
  by decide +kernel
theorem cert20_136 : verify mark20 false (1) 420 ⟨982141680996403200000,972897942433536000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_134 cert20_135
theorem cert20_137 : verify mark20 false (1) 420 ⟨975230859712878720000,979825257323942400000⟩ 10=true :=
  by decide +kernel
theorem cert20_138 : verify mark20 false (1) 420 ⟨2332917279342720000,2316423672460800000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_136 cert20_137
theorem cert20_139 : verify mark20 false (1) 420 ⟨977552746403304960000,977508833651481600000⟩ 10=true :=
  by decide +kernel
theorem cert20_140 : verify mark20 false (1) 420 ⟨979830798757239744000,975225344418420480000⟩ 9=true :=
  by decide +kernel
theorem cert20_141 : verify mark20 false (1) 420 ⟨2321965105758144000,2327401984884480000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_139 cert20_140
theorem cert20_142 : verify mark20 false (1) 420 ⟨5541433297344000,5515294458240000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_138 cert20_141
theorem cert20_143 : verify mark20 false (1) 420 ⟨979863602504814720000,975192409979020800000⟩ 10=true :=
  by decide +kernel
theorem cert20_144 : verify mark20 false (1) 420 ⟨977519890254769344000,977541715814388480000⟩ 9=true :=
  by decide +kernel
theorem cert20_145 : verify mark20 false (1) 420 ⟨2327480275748544000,2321886690426240000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_143 cert20_144
theorem cert20_146 : verify mark20 false (1) 420 ⟨2327415147507441600,2321951974104672000⟩ 10=true :=
  by decide +kernel
theorem cert20_147 : verify mark20 false (1) 420 ⟨5528457081201600,5528301643872000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_145 cert20_146
theorem cert20_148 : verify mark20 false (1) 420 ⟨13162622961600,13131653472000⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_142 cert20_147
theorem cert20_149 : verify mark20 false (1) 420 ⟨31265841600,31265136000⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert20_133 cert20_148
theorem cert20_150 : verify mark20 false (1) 420 ⟨414431403674980608000000,407644259835778560000000⟩ 10=true :=
  by decide +kernel
theorem cert20_151 : verify mark20 false (1) 420 ⟨408628690364597472000000,413460822103943040000000⟩ 9=true :=
  by decide +kernel
theorem cert20_152 : verify mark20 false (1) 420 ⟨984430528818912000000,970581571037568000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_150 cert20_151
theorem cert20_153 : verify mark20 false (1) 420 ⟨972919951085940480000,982119620316441600000⟩ 10=true :=
  by decide +kernel
theorem cert20_154 : verify mark20 false (1) 420 ⟨2338380048372480000,2310908502470400000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_152 cert20_153
theorem cert20_155 : verify mark20 false (1) 420 ⟨975247326808110720000,979808711813971200000⟩ 10=true :=
  by decide +kernel
theorem cert20_156 : verify mark20 false (1) 420 ⟨982125174787597008000,972914448922839360000⟩ 9=true :=
  by decide +kernel
theorem cert20_157 : verify mark20 false (1) 420 ⟨2316462973625808000,2332877885271360000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_155 cert20_156
theorem cert20_158 : verify mark20 false (1) 420 ⟨5554471155408000,5502163101120000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_154 cert20_157
theorem cert20_159 : verify mark20 false (1) 420 ⟨977563698204078720000,977497803311500800000⟩ 10=true :=
  by decide +kernel

end A256174Search
