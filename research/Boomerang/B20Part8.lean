import research.Boomerang.B20Part7

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert20_280 : verify mark20 false (1) 420 ⟨5541464340569640,5515263415544400⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_278 cert20_279
theorem cert20_281 : verify mark20 false (1) 420 ⟨5528426112594421,5528332761008820⟩ 10=true :=
  by decide +kernel
theorem cert20_282 : verify mark20 false (1) 420 ⟨13162697050021,13131579560820⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_280 cert20_281
theorem cert20_283 : verify mark20 false (1) 420 ⟨31265665621,31265312820⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_277 cert20_282
theorem cert20_284 : verify mark20 false (1) 420 ⟨74441221,74264820⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert20_268 cert20_283
theorem cert20_285 : verify mark20 false (1) 420 ⟨176821,176820⟩ 18=true :=
  join (by decide +kernel) rfl rfl cert20_243 cert20_284
theorem forward20 : verify mark20 false (1) 420 ⟨421,420⟩ 20=true :=
  join (by decide +kernel) rfl rfl cert20_176 cert20_285
theorem cert20_287 : verify mark20 true (-1) 420 ⟨166735267378283520000000000,170801981216778240000000000⟩ 10=true :=
  by decide +kernel
theorem cert20_288 : verify mark20 true (-1) 420 ⟨170404024219725542400000000,167141938762132992000000000⟩ 9=true :=
  by decide +kernel
theorem cert20_289 : verify mark20 true (-1) 420 ⟨397956997052697600000000,406671383849472000000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_287 cert20_288
theorem cert20_290 : verify mark20 true (-1) 420 ⟨405721561796490240000000,398925262252339200000000⟩ 10=true :=
  by decide +kernel
theorem cert20_291 : verify mark20 true (-1) 420 ⟨949822052981760000000,968265199641600000000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_289 cert20_290
theorem cert20_292 : verify mark20 true (-1) 420 ⟨404767128956843520000000,399893527451980800000000⟩ 10=true :=
  by decide +kernel
theorem cert20_293 : verify mark20 true (-1) 420 ⟨398927529222449472000000,405719256403157760000000⟩ 9=true :=
  by decide +kernel
theorem cert20_294 : verify mark20 true (-1) 420 ⟨965998229531328000000,952127446314240000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_292 cert20_293
theorem cert20_295 : verify mark20 true (-1) 420 ⟨2266970110272000000,2305393332480000000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_291 cert20_294
theorem cert20_296 : verify mark20 true (-1) 420 ⟨403808085330531840000000,400861792651622400000000⟩ 10=true :=
  by decide +kernel
theorem cert20_297 : verify mark20 true (-1) 420 ⟨399898072370264832000000,404762518170178560000000⟩ 9=true :=
  by decide +kernel
theorem cert20_298 : verify mark20 true (-1) 420 ⟨963720281357568000000,954432839646720000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_296 cert20_297
theorem cert20_299 : verify mark20 true (-1) 420 ⟨952132856931244800000,965992740499584000000⟩ 10=true :=
  by decide +kernel
theorem cert20_300 : verify mark20 true (-1) 420 ⟨2299982715475200000,2272459142016000000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_298 cert20_299
theorem cert20_301 : verify mark20 true (-1) 420 ⟨5410617004800000,5489031744000000⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert20_295 cert20_300
theorem cert20_302 : verify mark20 true (-1) 420 ⟨402844430917555200000000,401830057851264000000000⟩ 10=true :=
  by decide +kernel
theorem cert20_303 : verify mark20 true (-1) 420 ⟨400868626496143680000000,403801169150534400000000⟩ 9=true :=
  by decide +kernel
theorem cert20_304 : verify mark20 true (-1) 420 ⟨961431355120320000000,956738232979200000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_302 cert20_303
theorem cert20_305 : verify mark20 true (-1) 420 ⟨954443687018976000000,963709303294080000000⟩ 10=true :=
  by decide +kernel
theorem cert20_306 : verify mark20 true (-1) 420 ⟨2294545960224000000,2277948173760000000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_304 cert20_305
theorem cert20_307 : verify mark20 true (-1) 420 ⟨952138293686496000000,965987251467840000000⟩ 10=true :=
  by decide +kernel
theorem cert20_308 : verify mark20 true (-1) 420 ⟨963714779412285600000,954438263332848000000⟩ 9=true :=
  by decide +kernel
theorem cert20_309 : verify mark20 true (-1) 420 ⟨2272472055554400000,2299969646352000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_307 cert20_308
theorem cert20_310 : verify mark20 true (-1) 420 ⟨5476118205600000,5423686128000000⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert20_306 cert20_309
theorem cert20_311 : verify mark20 true (-1) 420 ⟨12913538400000,13069123200000⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert20_301 cert20_310
theorem cert20_312 : verify mark20 true (-1) 420 ⟨401876165717913600000000,402798323050905600000000⟩ 10=true :=
  by decide +kernel
theorem cert20_313 : verify mark20 true (-1) 420 ⟨401839191600086016000000,402835209344225280000000⟩ 9=true :=
  by decide +kernel
theorem cert20_314 : verify mark20 true (-1) 420 ⟨959131450819584000000,959043626311680000000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_312 cert20_313
theorem cert20_315 : verify mark20 true (-1) 420 ⟨956754543244953600000,961414888025088000000⟩ 10=true :=
  by decide +kernel
theorem cert20_316 : verify mark20 true (-1) 420 ⟨2289083066726400000,2283437205504000000⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert20_314 cert20_315
theorem cert20_317 : verify mark20 true (-1) 420 ⟨954454586667724800000,963698325230592000000⟩ 10=true :=
  by decide +kernel
theorem cert20_318 : verify mark20 true (-1) 420 ⟨961420351167521280000,956749106489702400000⟩ 9=true :=
  by decide +kernel
theorem cert20_319 : verify mark20 true (-1) 420 ⟨2277974063070720000,2294519821977600000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert20_317 cert20_318

end A256174Search
