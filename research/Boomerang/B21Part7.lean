import research.Boomerang.B21Part6

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert21_240 : verify mark21 false (1) 462 ⟨4531561768599343632,4521879300112419168⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_238 cert21_239
theorem cert21_241 : verify mark21 false (1) 462 ⟨9787617532710864,9787389937373664⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_237 cert21_240
theorem cert21_242 : verify mark21 false (1) 462 ⟨21184826704272,21139464731616⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_232 cert21_241
theorem cert21_243 : verify mark21 false (1) 462 ⟨45756417168,45755563392⟩ 17=true :=
  join (by decide +kernel) rfl rfl cert21_217 cert21_242
theorem cert21_244 : verify mark21 false (1) 462 ⟨451661131439014296624523776,443979411926598149107258368⟩ 10=true :=
  by decide +kernel
theorem cert21_245 : verify mark21 false (1) 462 ⟨444954953348764609663148544,450700137040904776821261312⟩ 9=true :=
  by decide +kernel
theorem cert21_246 : verify mark21 false (1) 462 ⟨975541422166460555890176,960994398109519803262464⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_244 cert21_245
theorem cert21_247 : verify mark21 false (1) 462 ⟨963101457303700924573056,973461347711678045493504⟩ 10=true :=
  by decide +kernel
theorem cert21_248 : verify mark21 false (1) 462 ⟨2107059194181121310592,2080074454782510396672⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_246 cert21_247
theorem cert21_249 : verify mark21 false (1) 462 ⟨965199511846562641076736,971381273256895535096832⟩ 10=true :=
  by decide +kernel
theorem cert21_250 : verify mark21 false (1) 462 ⟨973465898700570948997632,963096954978041222169600⟩ 9=true :=
  by decide +kernel
theorem cert21_251 : verify mark21 false (1) 462 ⟨2084625443675413900800,2102556868521418907136⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_249 cert21_250
theorem cert21_252 : verify mark21 false (1) 462 ⟨4550988892903504128,4502325659702403456⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_248 cert21_251
theorem cert21_253 : verify mark21 false (1) 462 ⟨967288561738104952773504,969301198802113024700160⟩ 10=true :=
  by decide +kernel
theorem cert21_254 : verify mark21 false (1) 462 ⟨971390355744094070666112,965190507195243236269824⟩ 9=true :=
  by decide +kernel
theorem cert21_255 : verify mark21 false (1) 462 ⟨2089156941981045965952,2098054542861716503680⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_253 cert21_254
theorem cert21_256 : verify mark21 false (1) 462 ⟨2102566698053019053856,2084615698381778181312⟩ 10=true :=
  by decide +kernel
theorem cert21_257 : verify mark21 false (1) 462 ⟨4512155191302550176,4541243599267784640⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_255 cert21_256
theorem cert21_258 : verify mark21 false (1) 462 ⟨9829531600146720,9745293635719488⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_252 cert21_257
theorem cert21_259 : verify mark21 false (1) 462 ⟨969368606978327859663360,967221124347330514303488⟩ 10=true :=
  by decide +kernel
theorem cert21_260 : verify mark21 false (1) 462 ⟨969314793297029920895616,967275054761125845563136⟩ 9=true :=
  by decide +kernel
theorem cert21_261 : verify mark21 false (1) 462 ⟨2093668949699406592128,2093552217202014100224⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_259 cert21_260
theorem cert21_262 : verify mark21 false (1) 462 ⟨2098074159737498460672,2089137451393774526976⟩ 10=true :=
  by decide +kernel
theorem cert21_263 : verify mark21 false (1) 462 ⟨4521942535484360448,4531498305632065152⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_261 cert21_262
theorem cert21_264 : verify mark21 false (1) 462 ⟨2102576485397200864128,2084605953088142461824⟩ 10=true :=
  by decide +kernel
theorem cert21_265 : verify mark21 false (1) 462 ⟨2089147217917795291872,2098064351299607482176⟩ 9=true :=
  by decide +kernel
theorem cert21_266 : verify mark21 false (1) 462 ⟨4541264829652830048,4512134097593381952⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_264 cert21_265
theorem cert21_267 : verify mark21 false (1) 462 ⟨9766524020764896,9808437890978496⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_263 cert21_266
theorem cert21_268 : verify mark21 false (1) 462 ⟨21230385045408,21093709168224⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_258 cert21_267
theorem cert21_269 : verify mark21 false (1) 462 ⟨971439647567231361746304,965141049892548003906816⟩ 10=true :=
  by decide +kernel
theorem cert21_270 : verify mark21 false (1) 462 ⟨967239211359378499686144,969350597675689050049536⟩ 9=true :=
  by decide +kernel
theorem cert21_271 : verify mark21 false (1) 462 ⟨2098161466830495779328,2089049891542311696768⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_269 cert21_270
theorem cert21_272 : verify mark21 false (1) 462 ⟨2093581579234559531040,2093639713818499433664⟩ 10=true :=
  by decide +kernel
theorem cert21_273 : verify mark21 false (1) 462 ⟨4531687692247834272,4521753011996345664⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_271 cert21_272
theorem cert21_274 : verify mark21 false (1) 462 ⟨2098093692238443744768,2089117960806503088000⟩ 10=true :=
  by decide +kernel
theorem cert21_275 : verify mark21 false (1) 462 ⟨2093649501481590485664,2093571791890377720768⟩ 9=true :=
  by decide +kernel
theorem cert21_276 : verify mark21 false (1) 462 ⟨4531540675087397664,4521900348066024000⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_274 cert21_275
theorem cert21_277 : verify mark21 false (1) 462 ⟨9787663091052000,9787344181810272⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_273 cert21_276
theorem cert21_278 : verify mark21 false (1) 462 ⟨2102586230553964337952,2084596207794506742336⟩ 10=true :=
  by decide +kernel
theorem cert21_279 : verify mark21 false (1) 462 ⟨2089137493763229859488,2098074117550080124224⟩ 9=true :=
  by decide +kernel

end A256174Search
