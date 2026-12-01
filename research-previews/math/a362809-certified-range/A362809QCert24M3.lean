import A362809QCert24M2

namespace A362809QCert24
open A362809FactorSearch

set_option maxHeartbeats 18000000
set_option maxRecDepth 64000

theorem piece210 : Closed 999999999999999999999999 ⟨17402812496566757,25353822928896000,61⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece211 : Closed 999999999999999999999999 ⟨15633034954543019,22818440636006400,59⟩ := by
  apply A362809Fast.closePiece _ 30 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece212 : Closed 999999999999999999999999 ⟨13863257412519281,19869298038374400,59⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece213 : Closed 999999999999999999999999 ⟨332617764990277,475384179916800,59⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece214 : Closed 999999999999999999999999 ⟨294962923670623,422563715481600,53⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [⟨15633034954543019,22818440636006400,59⟩,⟨17402812496566757,25353822928896000,61⟩] (allClosedCons piece211 (allClosedCons piece210 (allClosedNil _)))
  decide +kernel

theorem piece215 : Closed 999999999999999999999999 ⟨6275806886609,8803410739200,53⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨332617764990277,475384179916800,59⟩] (allClosedCons piece213 (allClosedNil _))
  decide +kernel

theorem piece216 : Closed 999999999999999999999999 ⟨12683405717836789,18179843486515200,59⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece217 : Closed 999999999999999999999999 ⟨12683405717836789,18179843486515200,53⟩ := by
  apply A362809Fast.closePiece _ 24 _ (by decide +kernel) [⟨12683405717836789,18179843486515200,59⟩] (allClosedCons piece216 (allClosedNil _))
  decide +kernel

theorem piece218 : Closed 999999999999999999999999 ⟨6859602876061,9603720806400,53⟩ := by
  apply A362809Fast.closePiece _ 15 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece219 : Closed 999999999999999999999999 ⟨269859696124187,378746739302400,47⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [⟨12683405717836789,18179843486515200,53⟩] (allClosedCons piece217 (allClosedNil _))
  decide +kernel

theorem piece220 : Closed 999999999999999999999999 ⟨6275806886609,8803410739200,47⟩ := by
  apply A362809Fast.closePiece _ 24 _ (by decide +kernel) [⟨294962923670623,422563715481600,53⟩,⟨13863257412519281,19869298038374400,59⟩,⟨6275806886609,8803410739200,53⟩] (allClosedCons piece214 (allClosedCons piece212 (allClosedCons piece215 (allClosedNil _))))
  decide +kernel

theorem piece221 : Closed 999999999999999999999999 ⟨2843863884589168103,4233661696180224000,79⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece222 : Closed 999999999999999999999999 ⟨548690697393241,794606174208000,79⟩ := by
  apply A362809Fast.closePiece _ 25 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece223 : Closed 999999999999999999999999 ⟨38957039514920111,57211644542976000,73⟩ := by
  apply A362809Fast.closePiece _ 35 _ (by decide +kernel) [⟨2843863884589168103,4233661696180224000,79⟩] (allClosedCons piece221 (allClosedNil _))
  decide +kernel

theorem piece224 : Closed 999999999999999999999999 ⟨660288805337629,953527409049600,73⟩ := by
  apply A362809Fast.closePiece _ 22 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece225 : Closed 999999999999999999999999 ⟨548690697393241,794606174208000,61⟩ := by
  apply A362809Fast.closePiece _ 35 _ (by decide +kernel) [⟨38957039514920111,57211644542976000,73⟩,⟨548690697393241,794606174208000,79⟩] (allClosedCons piece223 (allClosedCons piece222 (allClosedNil _)))
  decide +kernel

theorem piece226 : Closed 999999999999999999999999 ⟨10352654667797,14714929152000,61⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece227 : Closed 999999999999999999999999 ⟨9299842328699,13243436236800,59⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [⟨548690697393241,794606174208000,61⟩,⟨660288805337629,953527409049600,73⟩] (allClosedCons piece225 (allClosedCons piece224 (allClosedNil _)))
  decide +kernel

theorem piece228 : Closed 999999999999999999999999 ⟨3733377089,5109350400,53⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece229 : Closed 999999999999999999999999 ⟨175468723183,245248819200,53⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [⟨9299842328699,13243436236800,59⟩,⟨10352654667797,14714929152000,61⟩] (allClosedCons piece227 (allClosedCons piece226 (allClosedNil _)))
  decide +kernel

theorem piece230 : Closed 999999999999999999999999 ⟨160535214827,219818188800,47⟩ := by
  apply A362809Fast.closePiece _ 14 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece231 : Closed 999999999999999999999999 ⟨86822723,116121600,47⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece232 : Closed 999999999999999999999999 ⟨86822723,116121600,43⟩ := by
  apply A362809Fast.closePiece _ 14 _ (by decide +kernel) [⟨175468723183,245248819200,53⟩,⟨3733377089,5109350400,53⟩,⟨160535214827,219818188800,47⟩,⟨86822723,116121600,47⟩] (allClosedCons piece229 (allClosedCons piece228 (allClosedCons piece230 (allClosedCons piece231 (allClosedNil _)))))
  decide +kernel

theorem piece233 : Closed 999999999999999999999999 ⟨145948997363,200077516800,43⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨6275806886609,8803410739200,47⟩,⟨269859696124187,378746739302400,47⟩,⟨6859602876061,9603720806400,53⟩] (allClosedCons piece220 (allClosedCons piece219 (allClosedCons piece218 (allClosedNil _))))
  decide +kernel

theorem piece234 : Closed 999999999999999999999999 ⟨86822723,116121600,41⟩ := by
  apply A362809Fast.closePiece _ 22 _ (by decide +kernel) [⟨7194217650503,10300450406400,53⟩,⟨17920796167402973,26154131138150400,59⟩,⟨338128229573641,484335761817600,59⟩,⟨153068460649,214592716800,53⟩,⟨6581943807907,9232363929600,47⟩,⟨283023583740001,396996526080000,47⟩,⟨3559731643,4877107200,47⟩,⟨145948997363,200077516800,43⟩,⟨86822723,116121600,43⟩] (allClosedCons piece187 (allClosedCons piece166 (allClosedCons piece165 (allClosedCons piece188 (allClosedCons piece208 (allClosedCons piece207 (allClosedCons piece209 (allClosedCons piece233 (allClosedCons piece232 (allClosedNil _))))))))))
  decide +kernel

theorem piece235 : Closed 999999999999999999999999 ⟨305315402869696817,449727643304755200,61⟩ := by
  apply A362809Fast.closePiece _ 34 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece236 : Closed 999999999999999999999999 ⟨305315402869696817,449727643304755200,59⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨305315402869696817,449727643304755200,61⟩] (allClosedCons piece235 (allClosedNil _))
  decide +kernel

theorem piece237 : Closed 999999999999999999999999 ⟨6496072401482911,9369325902182400,61⟩ := by
  apply A362809Fast.closePiece _ 22 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece238 : Closed 999999999999999999999999 ⟨344291837278594283,505943598717849600,59⟩ := by
  apply A362809Fast.closePiece _ 36 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece239 : Closed 999999999999999999999999 ⟨7100358206272019,10221082802380800,59⟩ := by
  apply A362809Fast.closePiece _ 29 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece240 : Closed 999999999999999999999999 ⟨7100358206272019,10221082802380800,53⟩ := by
  apply A362809Fast.closePiece _ 35 _ (by decide +kernel) [⟨7100358206272019,10221082802380800,59⟩] (allClosedCons piece239 (allClosedNil _))
  decide +kernel

theorem piece241 : Closed 999999999999999999999999 ⟨151071451197277,212939225049600,47⟩ := by
  apply A362809Fast.closePiece _ 25 _ (by decide +kernel) [⟨7100358206272019,10221082802380800,53⟩] (allClosedCons piece240 (allClosedNil _))
  decide +kernel

theorem piece242 : Closed 999999999999999999999999 ⟨7446717143163337,10707801031065600,59⟩ := by
  apply A362809Fast.closePiece _ 27 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece243 : Closed 999999999999999999999999 ⟨7446717143163337,10707801031065600,53⟩ := by
  apply A362809Fast.closePiece _ 35 _ (by decide +kernel) [⟨7446717143163337,10707801031065600,59⟩] (allClosedCons piece242 (allClosedNil _))
  decide +kernel

theorem piece244 : Closed 999999999999999999999999 ⟨158440790280071,223079188147200,47⟩ := by
  apply A362809Fast.closePiece _ 23 _ (by decide +kernel) [⟨7446717143163337,10707801031065600,53⟩] (allClosedCons piece243 (allClosedNil _))
  decide +kernel

theorem piece245 : Closed 999999999999999999999999 ⟨151071451197277,212939225049600,43⟩ := by
  apply A362809Fast.closePiece _ 33 _ (by decide +kernel) [⟨305315402869696817,449727643304755200,59⟩,⟨344291837278594283,505943598717849600,59⟩,⟨6496072401482911,9369325902182400,61⟩,⟨151071451197277,212939225049600,47⟩] (allClosedCons piece236 (allClosedCons piece238 (allClosedCons piece237 (allClosedCons piece241 (allClosedNil _)))))
  decide +kernel

theorem piece246 : Closed 999999999999999999999999 ⟨3684669541397,5069981548800,43⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [⟨158440790280071,223079188147200,47⟩] (allClosedCons piece244 (allClosedNil _))
  decide +kernel

theorem piece247 : Closed 999999999999999999999999 ⟨11820099599776429,17260335990374400,61⟩ := by
  apply A362809Fast.closePiece _ 22 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece248 : Closed 999999999999999999999999 ⟨13158224082769987,19178151100416000,61⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece249 : Closed 999999999999999999999999 ⟨223020747165593,319635851673600,59⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [⟨13158224082769987,19178151100416000,61⟩] (allClosedCons piece248 (allClosedNil _))
  decide +kernel

theorem piece250 : Closed 999999999999999999999999 ⟨10481975116782871,15029544108902400,59⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece251 : Closed 999999999999999999999999 ⟨14837997369932113,21575419987968000,61⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece252 : Closed 999999999999999999999999 ⟨251491480846307,359590333132800,59⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [⟨14837997369932113,21575419987968000,61⟩] (allClosedCons piece251 (allClosedNil _))
  decide +kernel

theorem piece253 : Closed 999999999999999999999999 ⟨223020747165593,319635851673600,53⟩ := by
  apply A362809Fast.closePiece _ 34 _ (by decide +kernel) [⟨11820099599776429,17260335990374400,61⟩,⟨223020747165593,319635851673600,59⟩] (allClosedCons piece247 (allClosedCons piece249 (allClosedNil _)))
  decide +kernel

theorem piece254 : Closed 999999999999999999999999 ⟨4745122280119,6659080243200,53⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [⟨251491480846307,359590333132800,59⟩] (allClosedCons piece252 (allClosedNil _))
  decide +kernel

theorem piece255 : Closed 999999999999999999999999 ⟨9589892128120499,13751606073139200,59⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece256 : Closed 999999999999999999999999 ⟨9589892128120499,13751606073139200,53⟩ := by
  apply A362809Fast.closePiece _ 30 _ (by decide +kernel) [⟨9589892128120499,13751606073139200,59⟩] (allClosedCons piece255 (allClosedNil _))
  decide +kernel

theorem piece257 : Closed 999999999999999999999999 ⟨274886037204103,392280363417600,59⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece258 : Closed 999999999999999999999999 ⟨110351680933,151342732800,47⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [⟨274886037204103,392280363417600,59⟩] (allClosedCons piece257 (allClosedNil _))
  decide +kernel

theorem piece259 : Closed 999999999999999999999999 ⟨4745122280119,6659080243200,47⟩ := by
  apply A362809Fast.closePiece _ 29 _ (by decide +kernel) [⟨223020747165593,319635851673600,53⟩,⟨10481975116782871,15029544108902400,59⟩,⟨4745122280119,6659080243200,53⟩] (allClosedCons piece253 (allClosedCons piece250 (allClosedCons piece254 (allClosedNil _))))
  decide +kernel

theorem piece260 : Closed 999999999999999999999999 ⟨9143850633789313,13112680296038400,59⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece261 : Closed 999999999999999999999999 ⟨9143850633789313,13112680296038400,53⟩ := by
  apply A362809Fast.closePiece _ 31 _ (by decide +kernel) [⟨9143850633789313,13112680296038400,59⟩] (allClosedCons piece260 (allClosedNil _))
  decide +kernel

theorem piece262 : Closed 999999999999999999999999 ⟨194550013484879,273180839500800,47⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [⟨9143850633789313,13112680296038400,53⟩] (allClosedCons piece261 (allClosedNil _))
  decide +kernel

theorem piece263 : Closed 999999999999999999999999 ⟨5439530418673,7610377420800,53⟩ := by
  apply A362809Fast.closePiece _ 15 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece264 : Closed 999999999999999999999999 ⟨2691504413,3603398400,43⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [⟨5439530418673,7610377420800,53⟩] (allClosedCons piece263 (allClosedNil _))
  decide +kernel

theorem piece265 : Closed 999999999999999999999999 ⟨110351680933,151342732800,43⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [⟨4745122280119,6659080243200,47⟩,⟨9589892128120499,13751606073139200,53⟩,⟨110351680933,151342732800,47⟩] (allClosedCons piece259 (allClosedCons piece256 (allClosedCons piece258 (allClosedNil _))))
  decide +kernel

theorem piece266 : Closed 999999999999999999999999 ⟨16838414518307941,24456488155545600,59⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece267 : Closed 999999999999999999999999 ⟨317705934307697,452897928806400,53⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [⟨16838414518307941,24456488155545600,59⟩] (allClosedCons piece266 (allClosedNil _))
  decide +kernel

theorem piece268 : Closed 999999999999999999999999 ⟨290667131387893,405935501529600,47⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece269 : Closed 999999999999999999999999 ⟨6759700729951,9435373516800,47⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [⟨317705934307697,452897928806400,53⟩] (allClosedCons piece267 (allClosedNil _))
  decide +kernel

theorem piece270 : Closed 999999999999999999999999 ⟨277147729927991,387074965939200,47⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece271 : Closed 999999999999999999999999 ⟨3834203477,5105721600,43⟩ := by
  apply A362809Fast.closePiece _ 15 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece272 : Closed 999999999999999999999999 ⟨725687696552351,1042920603648000,61⟩ := by
  apply A362809Fast.closePiece _ 22 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece273 : Closed 999999999999999999999999 ⟨12299791466989,17382010060800,59⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨725687696552351,1042920603648000,61⟩] (allClosedCons piece272 (allClosedNil _))
  decide +kernel

theorem piece274 : Closed 999999999999999999999999 ⟨4937692279,6706022400,47⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [⟨12299791466989,17382010060800,59⟩] (allClosedCons piece273 (allClosedNil _))
  decide +kernel

theorem piece275 : Closed 999999999999999999999999 ⟨114830053,152409600,43⟩ := by
  apply A362809Fast.closePiece _ 13 _ (by decide +kernel) [⟨4937692279,6706022400,47⟩] (allClosedCons piece274 (allClosedNil _))
  decide +kernel

theorem piece276 : Closed 999999999999999999999999 ⟨3834203477,5105721600,41⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [⟨6759700729951,9435373516800,47⟩,⟨290667131387893,405935501529600,47⟩,⟨277147729927991,387074965939200,47⟩,⟨3834203477,5105721600,43⟩] (allClosedCons piece269 (allClosedCons piece268 (allClosedCons piece270 (allClosedCons piece271 (allClosedNil _)))))
  decide +kernel

theorem piece277 : Closed 999999999999999999999999 ⟨2691504413,3603398400,37⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [⟨151071451197277,212939225049600,43⟩,⟨3684669541397,5069981548800,43⟩,⟨110351680933,151342732800,43⟩,⟨194550013484879,273180839500800,47⟩,⟨2691504413,3603398400,43⟩] (allClosedCons piece245 (allClosedCons piece246 (allClosedCons piece265 (allClosedCons piece262 (allClosedCons piece264 (allClosedNil _))))))
  decide +kernel

theorem piece278 : Closed 999999999999999999999999 ⟨86822723,116121600,37⟩ := by
  apply A362809Fast.closePiece _ 28 _ (by decide +kernel) [⟨4873272619267,6862089830400,43⟩,⟨199804177389947,281509066137600,43⟩,⟨12731484147988931,18633514785177600,59⟩,⟨240216682037527,345065088614400,59⟩,⟨5110993234841,7188856012800,53⟩,⟨219772709098163,309284191641600,47⟩,⟨118860307787,163383091200,47⟩,⟨86822723,116121600,41⟩] (allClosedCons piece52 (allClosedCons piece51 (allClosedCons piece42 (allClosedCons piece43 (allClosedCons piece45 (allClosedCons piece50 (allClosedCons piece49 (allClosedCons piece234 (allClosedNil _)))))))))
  decide +kernel

theorem piece279 : Closed 999999999999999999999999 ⟨320667863335870219,468340879078195200,59⟩ := by
  apply A362809Fast.closePiece _ 33 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

end A362809QCert24
