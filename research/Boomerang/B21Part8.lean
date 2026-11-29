import research.Boomerang.B21Part7

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert21_280 : verify mark21 false (1) 462 ⟨4541285968723117152,4512113003884213728⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_278 cert21_279
theorem cert21_281 : verify mark21 false (1) 462 ⟨4521921487629581112,4531519490359731408⟩ 10=true :=
  by decide +kernel
theorem cert21_282 : verify mark21 false (1) 462 ⟨9808483745367384,9766478363385744⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_280 cert21_281
theorem cert21_283 : verify mark21 false (1) 462 ⟨21139563557112,21184727666256⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_277 cert21_282
theorem cert21_284 : verify mark21 false (1) 462 ⟨45854388888,45657379152⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert21_268 cert21_283
theorem cert21_285 : verify mark21 false (1) 462 ⟨98825496,99038016⟩ 18=true :=
  join (by decide +kernel) rfl rfl cert21_243 cert21_284
theorem cert21_286 : verify mark21 false (1) 462 ⟨214368,213444⟩ 20=true :=
  join (by decide +kernel) rfl rfl cert21_176 cert21_285
theorem cert21_287 : verify mark21 false (1) 462 ⟨209113306747453137437628853248,205116570490387257613165427712⟩ 10=true :=
  by decide +kernel
theorem cert21_288 : verify mark21 false (1) 462 ⟨205568235710055334308872832768,208669331486651433416821135872⟩ 9=true :=
  by decide +kernel
theorem cert21_289 : verify mark21 false (1) 462 ⟨451665219668076695707405056,443975260801704020807717376⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_287 cert21_288
theorem cert21_290 : verify mark21 false (1) 462 ⟨444950811092299445037941760,450704234255085994363665408⟩ 10=true :=
  by decide +kernel
theorem cert21_291 : verify mark21 false (1) 462 ⟨975550290595424230224384,960985412990701343739648⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_289 cert21_290
theorem cert21_292 : verify mark21 false (1) 462 ⟨445922201272881922509102336,449743248842095293019925760⟩ 10=true :=
  by decide +kernel
theorem cert21_293 : verify mark21 false (1) 462 ⟨450706341333518005079792448,444948731037292971658409856⟩ 9=true :=
  by decide +kernel
theorem cert21_294 : verify mark21 false (1) 462 ⟨963092491422712059866688,973470235588950850692480⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_292 cert21_293
theorem cert21_295 : verify mark21 false (1) 462 ⟨2107078432010716127040,2080055006473379531904⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_291 cert21_294
theorem cert21_296 : verify mark21 false (1) 462 ⟨446889431343451453221199104,448782263429104591676186112⟩ 10=true :=
  by decide +kernel
theorem cert21_297 : verify mark21 false (1) 462 ⟨449747453994392186861792256,445918041162868975750038528⟩ 9=true :=
  by decide +kernel
theorem cert21_298 : verify mark21 false (1) 462 ⟨965190565287595185606144,971390180582477471160576⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_296 cert21_297
theorem cert21_299 : verify mark21 false (1) 462 ⟨973474786619575194677184,963087989139148264672896⟩ 10=true :=
  by decide +kernel
theorem cert21_300 : verify mark21 false (1) 462 ⟨2084606037097723516608,2102576148446920933248⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_298 cert21_299
theorem cert21_301 : verify mark21 false (1) 462 ⟨4551030624343984704,4502283563795193792⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_295 cert21_300
theorem cert21_302 : verify mark21 false (1) 462 ⟨447852501304008037174232064,447821278016113890332446464⟩ 10=true :=
  by decide +kernel
theorem cert21_303 : verify mark21 false (1) 462 ⟨448788557650699241053404480,446883191178432033082603392⟩ 9=true :=
  by decide +kernel
theorem cert21_304 : verify mark21 false (1) 462 ⟨967279634585350720958016,969310125576004091628672⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_302 cert21_303
theorem cert21_305 : verify mark21 false (1) 462 ⟨971399263153321121055552,965181560720467595218560⟩ 10=true :=
  by decide +kernel
theorem cert21_306 : verify mark21 false (1) 462 ⟨2089137577317029426880,2098073864883125739456⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_304 cert21_305
theorem cert21_307 : verify mark21 false (1) 462 ⟨973479318159794500587456,963083486855584469479104⟩ 10=true :=
  by decide +kernel
theorem cert21_308 : verify mark21 false (1) 462 ⟨965186072833653515574576,971394721867899296108064⟩ 9=true :=
  by decide +kernel
theorem cert21_309 : verify mark21 false (1) 462 ⟨2102585978069046095472,2084596291895204479392⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_307 cert21_308
theorem cert21_310 : verify mark21 false (1) 462 ⟨4512113185920356016,4541285421824947488⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_306 cert21_309
theorem cert21_311 : verify mark21 false (1) 462 ⟨9829622125162224,9745202519037216⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_301 cert21_310
theorem cert21_312 : verify mark21 false (1) 462 ⟨448811411154551674368201216,446860292603123188988706816⟩ 10=true :=
  by decide +kernel
theorem cert21_313 : verify mark21 false (1) 462 ⟨447829652302439167654629120,447844181083982143656104448⟩ 9=true :=
  by decide +kernel
theorem cert21_314 : verify mark21 false (1) 462 ⟨969359699315978665922304,967230070569530712096768⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_312 cert21_313
theorem cert21_315 : verify mark21 false (1) 462 ⟨969323720196662009359488,967266127734659335376640⟩ 10=true :=
  by decide +kernel
theorem cert21_316 : verify mark21 false (1) 462 ⟨2093649627131297262720,2093571581319330545664⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_314 cert21_315
theorem cert21_317 : verify mark21 false (1) 462 ⟨971408306743354694801664,965172556153340004830976⟩ 10=true :=
  by decide +kernel
theorem cert21_318 : verify mark21 false (1) 462 ⟨967270649635280357002944,969319188656442703449216⟩ 9=true :=
  by decide +kernel
theorem cert21_319 : verify mark21 false (1) 462 ⟨2098093481940352171968,2089118086911991352448⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_317 cert21_318

end A256174Search
