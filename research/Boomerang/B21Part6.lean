import research.Boomerang.B21Part5

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert21_200 : verify mark21 false (1) 462 ⟨4521816429207206976,4531624411120329600⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_196 cert21_199
theorem cert21_201 : verify mark21 false (1) 462 ⟨9808710846580800,9766250472642048⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_191 cert21_200
theorem cert21_202 : verify mark21 false (1) 462 ⟨449759988118454083110931968,445905533877473680094278656⟩ 10=true :=
  by decide +kernel
theorem cert21_203 : verify mark21 false (1) 462 ⟨446876951246792322514384896,448794824625212798089082880⟩ 9=true :=
  by decide +kernel
theorem cert21_204 : verify mark21 false (1) 462 ⟨971417369318642420106240,965163493241285021849088⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_202 cert21_203
theorem cert21_205 : verify mark21 false (1) 462 ⟨967261606381649574205056,969328270848423188457216⟩ 10=true :=
  by decide +kernel
theorem cert21_206 : verify mark21 false (1) 462 ⟨2098113140364552355968,2089098470219231649024⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_204 cert21_205
theorem cert21_207 : verify mark21 false (1) 462 ⟨969350675805692831185920,967239172378203956808192⟩ 10=true :=
  by decide +kernel
theorem cert21_208 : verify mark21 false (1) 462 ⟨969332802431285101670784,967257084523488926517504⟩ 9=true :=
  by decide +kernel
theorem cert21_209 : verify mark21 false (1) 462 ⟨2093630053081144862592,2093591282203904668416⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_207 cert21_208
theorem cert21_210 : verify mark21 false (1) 462 ⟨4531582861913213568,4521858160647687552⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_206 cert21_209
theorem cert21_211 : verify mark21 false (1) 462 ⟨971430701513414792791680,965150073907984725159168⟩ 10=true :=
  by decide +kernel
theorem cert21_212 : verify mark21 false (1) 462 ⟨967248215968784230647936,969341632089371535810816⟩ 9=true :=
  by decide +kernel
theorem cert21_213 : verify mark21 false (1) 462 ⟨2098142060799505488768,2089069424043256980864⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_211 cert21_212
theorem cert21_214 : verify mark21 false (1) 462 ⟨2093601069639597605472,2093620265509368568896⟩ 10=true :=
  by decide +kernel
theorem cert21_215 : verify mark21 false (1) 462 ⟨4531645596340624608,4521795290136919872⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_213 cert21_214
theorem cert21_216 : verify mark21 false (1) 462 ⟨9787435692937056,9787571776293696⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_210 cert21_215
theorem cert21_217 : verify mark21 false (1) 462 ⟨21185220295008,21139070287104⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert21_201 cert21_216
theorem cert21_218 : verify mark21 false (1) 462 ⟨450712644326300072477021184,444942472902035914600768512⟩ 10=true :=
  by decide +kernel
theorem cert21_219 : verify mark21 false (1) 462 ⟨445915956809786184449392896,449749565380624670064465408⟩ 9=true :=
  by decide +kernel
theorem cert21_220 : verify mark21 false (1) 462 ⟨973483907750269848624384,963078945675402412555776⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_218 cert21_219
theorem cert21_221 : verify mark21 false (1) 462 ⟨965181541608925722031104,971399321287768977601536⟩ 10=true :=
  by decide +kernel
theorem cert21_222 : verify mark21 false (1) 462 ⟨2102595933523309475328,2084586462500871022848⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_220 cert21_221
theorem cert21_223 : verify mark21 false (1) 462 ⟨967275113358628681415424,969314734825268106578688⟩ 10=true :=
  by decide +kernel
theorem cert21_224 : verify mark21 false (1) 462 ⟨971403862594785456247488,965177029517015546985600⟩ 9=true :=
  by decide +kernel
theorem cert21_225 : verify mark21 false (1) 462 ⟨2089127769517349668800,2098083841613134429824⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_223 cert21_224
theorem cert21_226 : verify mark21 false (1) 462 ⟨4541307016478645952,4512091910175045504⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_222 cert21_225
theorem cert21_227 : verify mark21 false (1) 462 ⟨969359660924511290708736,967230148362767235555840⟩ 10=true :=
  by decide +kernel
theorem cert21_228 : verify mark21 false (1) 462 ⟨969323797906435651857408,967266089174808331324416⟩ 9=true :=
  by decide +kernel
theorem cert21_229 : verify mark21 false (1) 462 ⟨2093649543668416301568,2093571749702959384320⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_227 cert21_228
theorem cert21_230 : verify mark21 false (1) 462 ⟨2098093650142536535104,2089118003084643662208⟩ 10=true :=
  by decide +kernel
theorem cert21_231 : verify mark21 false (1) 462 ⟨4521900439577150784,4531540583772639360⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_229 cert21_230
theorem cert21_232 : verify mark21 false (1) 462 ⟨9808529402105280,9766432706006592⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_226 cert21_231
theorem cert21_233 : verify mark21 false (1) 462 ⟨971435184306573549911040,965145561900266364532992⟩ 10=true :=
  by decide +kernel
theorem cert21_234 : verify mark21 false (1) 462 ⟨967243713685220435454144,969346124648780765572224⟩ 9=true :=
  by decide +kernel
theorem cert21_235 : verify mark21 false (1) 462 ⟨2098151784954070921152,2089059657792784338816⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_233 cert21_234
theorem cert21_236 : verify mark21 false (1) 462 ⟨2093591324482834131648,2093630010803004288384⟩ 10=true :=
  by decide +kernel
theorem cert21_237 : verify mark21 false (1) 462 ⟨4531666690049792832,4521774151066632768⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_235 cert21_236
theorem cert21_238 : verify mark21 false (1) 462 ⟨2098103416393009177152,2089108236651937655616⟩ 10=true :=
  by decide +kernel
theorem cert21_239 : verify mark21 false (1) 462 ⟨2093639798420536999248,2093581537092896757984⟩ 9=true :=
  by decide +kernel

end A256174Search
