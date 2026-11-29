import research.Boomerang.B20Part6

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert20_240 : verify mark20 false (1) 420 ⟨5528395143281640,5528363729968800⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_238 cert20_239
theorem cert20_241 : verify mark20 false (1) 420 ⟨13162770785640,13131505648800⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_237 cert20_240
theorem cert20_242 : verify mark20 false (1) 420 ⟨31265489640,31265488800⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert20_232 cert20_241
theorem cert20_243 : verify mark20 false (1) 420 ⟨74441640,74264400⟩ 17=true :=
  join (by decide +kernel) rfl rfl cert20_217 cert20_242
theorem cert20_244 : verify mark20 false (1) 420 ⟨414433681623154368000000,407641954442446080000000⟩ 10=true :=
  by decide +kernel
theorem cert20_245 : verify mark20 false (1) 420 ⟨408626390408020243200000,413463105541148544000000⟩ 9=true :=
  by decide +kernel
theorem cert20_246 : verify mark20 false (1) 420 ⟨984435965574163200000,970576082005824000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_244 cert20_245
theorem cert20_247 : verify mark20 false (1) 420 ⟨972914475029968800000,982125070140816000000⟩ 10=true :=
  by decide +kernel
theorem cert20_248 : verify mark20 false (1) 420 ⟨2338393024144800000,2310895433347200000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_246 cert20_247
theorem cert20_249 : verify mark20 false (1) 420 ⟨975241863790145280000,979814174707468800000⟩ 10=true :=
  by decide +kernel
theorem cert20_250 : verify mark20 false (1) 420 ⟨982130624642940192000,972908972897984640000⟩ 9=true :=
  by decide +kernel
theorem cert20_251 : verify mark20 false (1) 420 ⟨2316449935471392000,2332890892160640000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_249 cert20_250
theorem cert20_252 : verify mark20 false (1) 420 ⟨5554502124192000,5502131984160000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_248 cert20_251
theorem cert20_253 : verify mark20 false (1) 420 ⟨977558248286353440000,977503279274121600000⟩ 10=true :=
  by decide +kernel
theorem cert20_254 : verify mark20 false (1) 420 ⟨979825257511088688000,975230859526176960000⟩ 9=true :=
  by decide +kernel
theorem cert20_255 : verify mark20 false (1) 420 ⟨2321978236967088000,2327388760176480000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_253 cert20_254
theorem cert20_256 : verify mark20 false (1) 420 ⟨2332904085974473200,2316436835157144000⟩ 10=true :=
  by decide +kernel
theorem cert20_257 : verify mark20 false (1) 420 ⟨5515325797993200,5541401809944000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_255 cert20_256
theorem cert20_258 : verify mark20 false (1) 420 ⟨13193813833200,13100314248000⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_252 cert20_257
theorem cert20_259 : verify mark20 false (1) 420 ⟨979863628518593280000,975192383840774400000⟩ 10=true :=
  by decide +kernel
theorem cert20_260 : verify mark20 false (1) 420 ⟨977519864178608688000,977541741890400960000⟩ 9=true :=
  by decide +kernel
theorem cert20_261 : verify mark20 false (1) 420 ⟨2327480337834288000,2321886628192320000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_259 cert20_260
theorem cert20_262 : verify mark20 false (1) 420 ⟨2327415085421697600,2321952036338592000⟩ 10=true :=
  by decide +kernel
theorem cert20_263 : verify mark20 false (1) 420 ⟨5528457229377600,5528301495696000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_261 cert20_262
theorem cert20_264 : verify mark20 false (1) 420 ⟨2332917217405857600,2316423734842896000⟩ 10=true :=
  by decide +kernel
theorem cert20_265 : verify mark20 false (1) 420 ⟨2321965167992417640,2327401922799088800⟩ 9=true :=
  by decide +kernel
theorem cert20_266 : verify mark20 false (1) 420 ⟨5541433149521640,5515294606768800⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_264 cert20_265
theorem cert20_267 : verify mark20 false (1) 420 ⟨13131653825640,13162622608800⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_263 cert20_266
theorem cert20_268 : verify mark20 false (1) 420 ⟨31339577640,31191224400⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert20_258 cert20_267
theorem cert20_269 : verify mark20 false (1) 420 ⟨982158004486864800000,972881488407427200000⟩ 10=true :=
  by decide +kernel
theorem cert20_270 : verify mark20 false (1) 420 ⟨975214444645500192000,979841619990656640000⟩ 9=true :=
  by decide +kernel
theorem cert20_271 : verify mark20 false (1) 420 ⟨2332956238072992000,2316384496208160000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_269 cert20_270
theorem cert20_272 : verify mark20 false (1) 420 ⟨2321926022486473200,2327441036891544000⟩ 10=true :=
  by decide +kernel
theorem cert20_273 : verify mark20 false (1) 420 ⟨5541526278313200,5515201181448000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_271 cert20_272
theorem cert20_274 : verify mark20 false (1) 420 ⟨2327441285902017600,2321925835710096000⟩ 10=true :=
  by decide +kernel
theorem cert20_275 : verify mark20 false (1) 420 ⟨2327454199736417640,2321912891055088800⟩ 9=true :=
  by decide +kernel
theorem cert20_276 : verify mark20 false (1) 420 ⟨5528364026321640,5528394846928800⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_274 cert20_275
theorem cert20_277 : verify mark20 false (1) 420 ⟨13162844873640,13131431384400⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_273 cert20_276
theorem cert20_278 : verify mark20 false (1) 420 ⟨2332930286454793200,2316410634528648000⟩ 10=true :=
  by decide +kernel
theorem cert20_279 : verify mark20 false (1) 420 ⟨2321952098869217640,2327415023039248800⟩ 9=true :=
  by decide +kernel

end A256174Search
