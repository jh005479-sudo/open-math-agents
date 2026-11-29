import research.Boomerang.B21Part3

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert21_120 : verify mark21 false (1) 462 ⟨969323836633941351290112,967266011044804550188032⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_118 cert21_119
theorem cert21_121 : verify mark21 false (1) 462 ⟨969359582878699323991680,967230187259385497285376⟩ 10=true :=
  by decide +kernel
theorem cert21_122 : verify mark21 false (1) 462 ⟨2093571833894773803648,2093649374555854004736⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_120 cert21_121
theorem cert21_123 : verify mark21 false (1) 462 ⟨4531708602934748928,4521731872926058560⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_117 cert21_122
theorem cert21_124 : verify mark21 false (1) 462 ⟨449753788386469346040188928,445911760564814872543590144⟩ 10=true :=
  by decide +kernel
theorem cert21_125 : verify mark21 false (1) 462 ⟨446883164485627750970709312,448788611415549833329055616⟩ 9=true :=
  by decide +kernel
theorem cert21_126 : verify mark21 false (1) 462 ⟨971403920812878427119168,965176970919512711133312⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_124 cert21_125
theorem cert21_127 : verify mark21 false (1) 462 ⟨967275054887413567192128,969314793170195499172992⟩ 10=true :=
  by decide +kernel
theorem cert21_128 : verify mark21 false (1) 462 ⟨2098083967900856058816,2089127642682927946176⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_126 cert21_127
theorem cert21_129 : verify mark21 false (1) 462 ⟨969364095012705406246848,967225665527512571226816⟩ 10=true :=
  by decide +kernel
theorem cert21_130 : verify mark21 false (1) 462 ⟨969319324689776876548656,967270532966109058690080⟩ 9=true :=
  by decide +kernel
theorem cert21_131 : verify mark21 false (1) 462 ⟨2093659162264305321840,2093562046596347556768⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_129 cert21_130
theorem cert21_132 : verify mark21 false (1) 462 ⟨4531519581377375664,4521921304508502048⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_128 cert21_131
theorem cert21_133 : verify mark21 false (1) 462 ⟨9787708451317104,9787298426246880⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_123 cert21_132
theorem cert21_134 : verify mark21 false (1) 462 ⟨450708520156762399556048640,444946624026930042900309504⟩ 10=true :=
  by decide +kernel
theorem cert21_135 : verify mark21 false (1) 462 ⟨445920098988458112551140608,449745432225968178683970048⟩ 9=true :=
  by decide +kernel
theorem cert21_136 : verify mark21 false (1) 462 ⟨973474961528069650831104,963087930794220872078592⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_134 cert21_135
theorem cert21_137 : verify mark21 false (1) 462 ⟨965190507321530957898816,971390355617259648943488⟩ 10=true :=
  by decide +kernel
theorem cert21_138 : verify mark21 false (1) 462 ⟨2102576527310085820224,2084605910810001887616⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_136 cert21_137
theorem cert21_139 : verify mark21 false (1) 462 ⟨967284059580828879208704,969305749706449647055872⟩ 10=true :=
  by decide +kernel
theorem cert21_140 : verify mark21 false (1) 462 ⟨971394896882180220379776,965185995187524875643648⟩ 9=true :=
  by decide +kernel
theorem cert21_141 : verify mark21 false (1) 462 ⟨2089147175730573323904,2098064393304003565056⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_139 cert21_140
theorem cert21_142 : verify mark21 false (1) 462 ⟨4541264920571436288,4512134006082255168⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_138 cert21_141
theorem cert21_143 : verify mark21 false (1) 462 ⟨969368587572114636008256,967221143795639645168256⟩ 10=true :=
  by decide +kernel
theorem cert21_144 : verify mark21 false (1) 462 ⟨969314812703243144550720,967275035312816714698368⟩ 9=true :=
  by decide +kernel
theorem cert21_145 : verify mark21 false (1) 462 ⟨2093668907603499382464,2093552259297921309888⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_143 cert21_144
theorem cert21_146 : verify mark21 false (1) 462 ⟨2098074201742091765808,2089137409206750635040⟩ 10=true :=
  by decide +kernel
theorem cert21_147 : verify mark21 false (1) 462 ⟨4521942444170455920,4531498396748747424⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_145 cert21_146
theorem cert21_148 : verify mark21 false (1) 462 ⟨9808438088200752,9766523822688864⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_142 cert21_147
theorem cert21_149 : verify mark21 false (1) 462 ⟨21139661953872,21184628628240⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert21_133 cert21_148
theorem cert21_150 : verify mark21 false (1) 462 ⟨451659073846804869393798912,443981487489045213257028864⟩ 10=true :=
  by decide +kernel
theorem cert21_151 : verify mark21 false (1) 462 ⟨444957024447824728279454784,450698074956135940360775040⟩ 9=true :=
  by decide +kernel
theorem cert21_152 : verify mark21 false (1) 462 ⟨975536958779515022425920,960998890668929033023872⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_150 cert21_151
theorem cert21_153 : verify mark21 false (1) 462 ⟨963105940181051496111744,973456874600577946596864⟩ 10=true :=
  by decide +kernel
theorem cert21_154 : verify mark21 false (1) 462 ⟨2107049512122463087872,2080084178937075829056⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_152 cert21_153
theorem cert21_155 : verify mark21 false (1) 462 ⟨965203984999758647183040,971376790421640870767808⟩ 10=true :=
  by decide +kernel
theorem cert21_156 : verify mark21 false (1) 462 ⟨973461425568468454837296,963101437834343840103456⟩ 9=true :=
  by decide +kernel
theorem cert21_157 : verify mark21 false (1) 462 ⟨2084635146827584069488,2102547165414807079584⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_155 cert21_156
theorem cert21_158 : verify mark21 false (1) 462 ⟨4550967890508240432,4502346707656008288⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_154 cert21_157
theorem cert21_159 : verify mark21 false (1) 462 ⟨967293025125050486237760,969296706242703794938752⟩ 10=true :=
  by decide +kernel

end A256174Search
