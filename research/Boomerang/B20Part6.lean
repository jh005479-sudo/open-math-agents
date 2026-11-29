import research.Boomerang.B20Part5

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert20_200 : verify mark20 false (1) 420 ⟨5515294754592000,5541432704640000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_196 cert20_199
theorem cert20_201 : verify mark20 false (1) 420 ⟨13193887392000,13100240160000⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert20_191 cert20_200
theorem cert20_202 : verify mark20 false (1) 420 ⟨412515638282784960000000,409583095628394240000000⟩ 10=true :=
  by decide +kernel
theorem cert20_203 : verify mark20 false (1) 420 ⟨410562953819908646400000,411540440436050688000000⟩ 9=true :=
  by decide +kernel
theorem cert20_204 : verify mark20 false (1) 420 ⟨979858191514406400000,975197846734272000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_202 cert20_203
theorem cert20_205 : verify mark20 false (1) 420 ⟨977525314095889440000,977536291879324800000⟩ 10=true :=
  by decide +kernel
theorem cert20_206 : verify mark20 false (1) 420 ⟨2327467361617440000,2321899635081600000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_204 cert20_205
theorem cert20_207 : verify mark20 false (1) 420 ⟨979841724792577920000,975214392244243200000⟩ 10=true :=
  by decide +kernel
theorem cert20_208 : verify mark20 false (1) 420 ⟨977541820305584688000,977519785763424960000⟩ 9=true :=
  by decide +kernel
theorem cert20_209 : verify mark20 false (1) 420 ⟨2327428061341488000,2321939029152960000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_207 cert20_208
theorem cert20_210 : verify mark20 false (1) 420 ⟨5528426259888000,5528332464480000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_206 cert20_209
theorem cert20_211 : verify mark20 false (1) 420 ⟨982147078824337440000,972892492609161600000⟩ 10=true :=
  by decide +kernel
theorem cert20_212 : verify mark20 false (1) 420 ⟨975225422771370288000,979830668127648960000⟩ 9=true :=
  by decide +kernel
theorem cert20_213 : verify mark20 false (1) 420 ⟨2332930162208688000,2316410696688480000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_211 cert20_212
theorem cert20_214 : verify mark20 false (1) 420 ⟨2321952160732873200,2327414898645144000⟩ 10=true :=
  by decide +kernel
theorem cert20_215 : verify mark20 false (1) 420 ⟨5541464044393200,5515263563544000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_213 cert20_214
theorem cert20_216 : verify mark20 false (1) 420 ⟨13131579913200,13162696344000⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_210 cert20_215
theorem cert20_217 : verify mark20 false (1) 420 ⟨31339753200,31191048000⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert20_201 cert20_216
theorem cert20_218 : verify mark20 false (1) 420 ⟨413476970835333888000000,408612525035420160000000⟩ 10=true :=
  by decide +kernel
theorem cert20_219 : verify mark20 false (1) 420 ⟨409594677616065312000000,412504083870963840000000⟩ 9=true :=
  by decide +kernel
theorem cert20_220 : verify mark20 false (1) 420 ⟨982152580645152000000,972886964370048000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_218 cert20_219
theorem cert20_221 : verify mark20 false (1) 420 ⟨975219907663169280000,979836183110937600000⟩ 10=true :=
  by decide +kernel
theorem cert20_222 : verify mark20 false (1) 420 ⟨2332943293121280000,2316397534214400000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_220 cert20_221
theorem cert20_223 : verify mark20 false (1) 420 ⟨977541820491841920000,977519785576723200000⟩ 10=true :=
  by decide +kernel
theorem cert20_224 : verify mark20 false (1) 420 ⟨979841724606320688000,975214392430944960000⟩ 9=true :=
  by decide +kernel
theorem cert20_225 : verify mark20 false (1) 420 ⟨2321939029597488000,2327428060896960000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_223 cert20_224
theorem cert20_226 : verify mark20 false (1) 420 ⟨5541495383088000,5515232224320000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_222 cert20_225
theorem cert20_227 : verify mark20 false (1) 420 ⟨979852702856065920000,975203388042508800000⟩ 10=true :=
  by decide +kernel
theorem cert20_228 : verify mark20 false (1) 420 ⟨977530842304478784000,977530790027393280000⟩ 9=true :=
  by decide +kernel
theorem cert20_229 : verify mark20 false (1) 420 ⟨2327454261969984000,2321912828672640000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_227 cert20_228
theorem cert20_230 : verify mark20 false (1) 420 ⟨2327441223668097600,2321925898092192000⟩ 10=true :=
  by decide +kernel
theorem cert20_231 : verify mark20 false (1) 420 ⟨5528394995457600,5528363877792000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_229 cert20_230
theorem cert20_232 : verify mark20 false (1) 420 ⟨13162771137600,13131505296000⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_226 cert20_231
theorem cert20_233 : verify mark20 false (1) 420 ⟨982152554755841280000,972886990508294400000⟩ 10=true :=
  by decide +kernel
theorem cert20_234 : verify mark20 false (1) 420 ⟨975219933739626288000,979836157159392960000⟩ 9=true :=
  by decide +kernel
theorem cert20_235 : verify mark20 false (1) 420 ⟨2332943231331888000,2316397596448320000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_233 cert20_234
theorem cert20_236 : verify mark20 false (1) 420 ⟨2321939091683937600,2327427998959392000⟩ 10=true :=
  by decide +kernel
theorem cert20_237 : verify mark20 false (1) 420 ⟨5541495235617600,5515232372496000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_235 cert20_236
theorem cert20_238 : verify mark20 false (1) 420 ⟨2327454323908257600,2321912766586896000⟩ 10=true :=
  by decide +kernel
theorem cert20_239 : verify mark20 false (1) 420 ⟨2327441161730177640,2321925960178288800⟩ 9=true :=
  by decide +kernel

end A256174Search
