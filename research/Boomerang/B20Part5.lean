import research.Boomerang.B20Part4

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert20_160 : verify mark20 false (1) 420 ⟨979819794555505344000,975236322481908480000⟩ 9=true :=
  by decide +kernel
theorem cert20_161 : verify mark20 false (1) 420 ⟨2321991244004544000,2327375722170240000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_159 cert20_160
theorem cert20_162 : verify mark20 false (1) 420 ⟨2332891079011281600,2316449873237472000⟩ 10=true :=
  by decide +kernel
theorem cert20_163 : verify mark20 false (1) 420 ⟨5515356841041600,5541370767072000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_161 cert20_162
theorem cert20_164 : verify mark20 false (1) 420 ⟨13193739921600,13100388336000⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_158 cert20_163
theorem cert20_165 : verify mark20 false (1) 420 ⟨979869065273844480000,975186894809030400000⟩ 10=true :=
  by decide +kernel
theorem cert20_166 : verify mark20 false (1) 420 ⟨977514388122637008000,977547191714775360000⟩ 9=true :=
  by decide +kernel
theorem cert20_167 : verify mark20 false (1) 420 ⟨2327493313606608000,2321873559069120000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_165 cert20_166
theorem cert20_168 : verify mark20 false (1) 420 ⟨2327402047267281600,2321965043227872000⟩ 10=true :=
  by decide +kernel
theorem cert20_169 : verify mark20 false (1) 420 ⟨5528488198161600,5528270378736000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_167 cert20_168
theorem cert20_170 : verify mark20 false (1) 420 ⟨2332904210368401600,2316436772849136000⟩ 10=true :=
  by decide +kernel
theorem cert20_171 : verify mark20 false (1) 420 ⟨2321978174955609240,2327388884718760800⟩ 9=true :=
  by decide +kernel
theorem cert20_172 : verify mark20 false (1) 420 ⟨5541402106473240,5515325649640800⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_170 cert20_171
theorem cert20_173 : verify mark20 false (1) 420 ⟨13131727737240,13162548520800⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_169 cert20_172
theorem cert20_174 : verify mark20 false (1) 420 ⟨31339401240,31191400800⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert20_164 cert20_173
theorem cert20_175 : verify mark20 false (1) 420 ⟨74265240,74440800⟩ 17=true :=
  join (by decide +kernel) rfl rfl cert20_149 cert20_174
theorem cert20_176 : verify mark20 false (1) 420 ⟨177240,176400⟩ 19=true :=
  join (by decide +kernel) rfl rfl cert20_108 cert20_175
theorem cert20_177 : verify mark20 false (1) 420 ⟨174470738058220262400000000,171208652600627712000000000⟩ 10=true :=
  by decide +kernel
theorem cert20_178 : verify mark20 false (1) 420 ⟨171623088549220976640000000,174063098409171148800000000⟩ 9=true :=
  by decide +kernel
theorem cert20_179 : verify mark20 false (1) 420 ⟨414435948593264640000000,407639649049113600000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_177 cert20_178
theorem cert20_180 : verify mark20 false (1) 420 ⟨408624090425304768000000,413465378000290560000000⟩ 10=true :=
  by decide +kernel
theorem cert20_181 : verify mark20 false (1) 420 ⟨984441376191168000000,970570592974080000000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_179 cert20_180
theorem cert20_182 : verify mark20 false (1) 420 ⟨409603910036767488000000,412494807407316480000000⟩ 10=true :=
  by decide +kernel
theorem cert20_183 : verify mark20 false (1) 420 ⟨413467716406228243200000,408621779542940544000000⟩ 9=true :=
  by decide +kernel
theorem cert20_184 : verify mark20 false (1) 420 ⟨972908998911763200000,982130493826944000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_182 cert20_183
theorem cert20_185 : verify mark20 false (1) 420 ⟨2338405937683200000,2310882364224000000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_181 cert20_184
theorem cert20_186 : verify mark20 false (1) 420 ⟨410579107883501760000000,411524236814342400000000⟩ 10=true :=
  by decide +kernel
theorem cert20_187 : verify mark20 false (1) 420 ⟨412499473214990112000000,409599288272039040000000⟩ 9=true :=
  by decide +kernel
theorem cert20_188 : verify mark20 false (1) 420 ⟨975236400647712000000,979819611462720000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_186 cert20_187
theorem cert20_189 : verify mark20 false (1) 420 ⟨982136048359888800000,972903496810896000000⟩ 10=true :=
  by decide +kernel
theorem cert20_190 : verify mark20 false (1) 420 ⟨2316436897168800000,2332903836816000000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_188 cert20_189
theorem cert20_191 : verify mark20 false (1) 420 ⟨5554532944800000,5502100867200000⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_185 cert20_190
theorem cert20_192 : verify mark20 false (1) 420 ⟨411549683965507584000000,410553666221368320000000⟩ 10=true :=
  by decide +kernel
theorem cert20_193 : verify mark20 false (1) 420 ⟨411531219019550246400000,410572175236409088000000⟩ 9=true :=
  by decide +kernel
theorem cert20_194 : verify mark20 false (1) 420 ⟨977552798181926400000,977508729098496000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_192 cert20_193
theorem cert20_195 : verify mark20 false (1) 420 ⟨979830694328129280000,975225396445977600000⟩ 10=true :=
  by decide +kernel
theorem cert20_196 : verify mark20 false (1) 420 ⟨2321965229633280000,2327401735948800000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_194 cert20_195
theorem cert20_197 : verify mark20 false (1) 420 ⟨982141576692353280000,972897994710028800000⟩ 10=true :=
  by decide +kernel
theorem cert20_198 : verify mark20 false (1) 420 ⟨975230911740732192000,979825152895424640000⟩ 9=true :=
  by decide +kernel
theorem cert20_199 : verify mark20 false (1) 420 ⟨2332917030703392000,2316423796928640000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_197 cert20_198

end A256174Search
