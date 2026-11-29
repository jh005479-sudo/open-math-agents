import research.Boomerang.B21Part8

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert21_320 : verify mark21 false (1) 462 ⟨4521900621021626304,4531540219305910272⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_316 cert21_319
theorem cert21_321 : verify mark21 false (1) 462 ⟨973483830209608768423296,963078984572020674285312⟩ 10=true :=
  by decide +kernel
theorem cert21_322 : verify mark21 false (1) 462 ⟨965181580337524821651072,971399243662916082981120⟩ 9=true :=
  by decide +kernel
theorem cert21_323 : verify mark21 false (1) 462 ⟨2102595765504147365760,2084586546692685442176⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_321 cert21_322
theorem cert21_324 : verify mark21 false (1) 462 ⟨2089127853345091803552,2098083673411738955712⟩ 10=true :=
  by decide +kernel
theorem cert21_325 : verify mark21 false (1) 462 ⟨4541306652406361376,4512092092408410048⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_323 cert21_324
theorem cert21_326 : verify mark21 false (1) 462 ⟨9766433100451104,9808528613216256⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_320 cert21_325
theorem cert21_327 : verify mark21 false (1) 462 ⟨21230581413888,21093511945968⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert21_311 cert21_326
theorem cert21_328 : verify mark21 false (1) 462 ⟨449766160895082364803106560,445899307190132487644967168⟩ 10=true :=
  by decide +kernel
theorem cert21_329 : verify mark21 false (1) 462 ⟨446870737949611966665466176,448801010879519307470541696⟩ 9=true :=
  by decide +kernel
theorem cert21_330 : verify mark21 false (1) 462 ⟨971430759479479020499008,965150015563057332564864⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_328 cert21_329
theorem cert21_331 : verify mark21 false (1) 462 ⟨967248157749597859588992,969341690181723485147136⟩ 10=true :=
  by decide +kernel
theorem cert21_332 : verify mark21 false (1) 462 ⟨2098142186540527024128,2089069297755535351872⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_330 cert21_331
theorem cert21_333 : verify mark21 false (1) 462 ⟨969337256346104812867008,967252620883967949795264⟩ 10=true :=
  by decide +kernel
theorem cert21_334 : verify mark21 false (1) 462 ⟨969346221827592584151792,967243635954581072715936⟩ 9=true :=
  by decide +kernel
theorem cert21_335 : verify mark21 false (1) 462 ⟨2093600943624634356528,2093620391523740151072⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_333 cert21_334
theorem cert21_336 : verify mark21 false (1) 462 ⟨4531645869099004656,4521795016786873056⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_332 cert21_335
theorem cert21_337 : verify mark21 false (1) 462 ⟨971417311352578192398912,965163551586212414443392⟩ 10=true :=
  by decide +kernel
theorem cert21_338 : verify mark21 false (1) 462 ⟨967261664600835945264000,969328212756071239120896⟩ 9=true :=
  by decide +kernel
theorem cert21_339 : verify mark21 false (1) 462 ⟨2098113014623530820608,2089098596506953278016⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_337 cert21_338
theorem cert21_340 : verify mark21 false (1) 462 ⟨2093630179096108111536,2093591156189533086240⟩ 10=true :=
  by decide +kernel
theorem cert21_341 : verify mark21 false (1) 462 ⟨4531582589154833520,4521858433997734368⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_339 cert21_340
theorem cert21_342 : verify mark21 false (1) 462 ⟨9787572367960464,9787435101270288⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_336 cert21_341
theorem cert21_343 : verify mark21 false (1) 462 ⟨973488322769017998184704,963074482288456879091520⟩ 10=true :=
  by decide +kernel
theorem cert21_344 : verify mark21 false (1) 462 ⟨965177087799209103835632,971403745967527831779744⟩ 9=true :=
  by decide +kernel
theorem cert21_345 : verify mark21 false (1) 462 ⟨2102605510752224744112,2084576801490166404960⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_343 cert21_344
theorem cert21_346 : verify mark21 false (1) 462 ⟨2089118129281840275696,2098093439753328280032⟩ 10=true :=
  by decide +kernel
theorem cert21_347 : verify mark21 false (1) 462 ⟨4541327791673870736,4512070998896464080⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_345 cert21_346
theorem cert21_348 : verify mark21 false (1) 462 ⟨2093639924298627148752,2093581368754431815952⟩ 10=true :=
  by decide +kernel
theorem cert21_349 : verify mark21 false (1) 462 ⟨2098103248327796311140,2089108362894396776856⟩ 9=true :=
  by decide +kernel
theorem cert21_350 : verify mark21 false (1) 462 ⟨4521879573364495188,4531561404230371896⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_348 cert21_349
theorem cert21_351 : verify mark21 false (1) 462 ⟨9808574468031108,9766387443498840⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_347 cert21_350
theorem cert21_352 : verify mark21 false (1) 462 ⟨21139366760820,21184924461624⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_342 cert21_351
theorem cert21_353 : verify mark21 false (1) 462 ⟨45854814852,45656952264⟩ 17=true :=
  join (by decide +kernel) rfl rfl cert21_327 cert21_352
theorem cert21_354 : verify mark21 false (1) 462 ⟨450716750525600108478948096,444938321777141786301227520⟩ 10=true :=
  by decide +kernel
theorem cert21_355 : verify mark21 false (1) 462 ⟨445911814592217638085915648,449753680565043524525915136⟩ 9=true :=
  by decide +kernel
theorem cert21_356 : verify mark21 false (1) 462 ⟨973492815075851784688128,963069960556583953032960⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_354 cert21_355
theorem cert21_357 : verify mark21 false (1) 462 ⟨965172575812128671744064,971408248061660044530048⟩ 10=true :=
  by decide +kernel
theorem cert21_358 : verify mark21 false (1) 462 ⟨2102615255544718711104,2084567014191740158080⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_356 cert21_357
theorem cert21_359 : verify mark21 false (1) 462 ⟨967266166968044854783488,969323681047468304371968⟩ 10=true :=
  by decide +kernel

end A256174Search
