import A362809QCert24M1

namespace A362809QCert24
open A362809FactorSearch

set_option maxHeartbeats 18000000
set_option maxRecDepth 64000

theorem piece140 : Closed 999999999999999999999999 ⟨2571796119919462943,3841655983570944000,113⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨2571796119919462943,3841655983570944000,299⟩] (allClosedCons piece139 (allClosedNil _))
  decide +kernel

theorem piece141 : Closed 999999999999999999999999 ⟨2757709092443761469,4116059982397440000,229⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece142 : Closed 999999999999999999999999 ⟨3005593055809492837,4481931980832768000,157⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece143 : Closed 999999999999999999999999 ⟨3315448010016657047,4939271978876928000,109⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece144 : Closed 999999999999999999999999 ⟨30985495420716421,45733999804416000,103⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨3315448010016657047,4939271978876928000,109⟩] (allClosedCons piece143 (allClosedNil _))
  decide +kernel

theorem piece145 : Closed 999999999999999999999999 ⟨2783176622926542089,4153141603860480000,199⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece146 : Closed 999999999999999999999999 ⟨2984370113740508987,4449794575564800000,157⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece147 : Closed 999999999999999999999999 ⟨3252628101492464851,4845331871170560000,107⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece148 : Closed 999999999999999999999999 ⟨3135477461271673999,4672284304343040000,127⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece149 : Closed 999999999999999999999999 ⟨424458841379677,618027024384000,97⟩ := by
  apply A362809Fast.closePiece _ 24 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece150 : Closed 999999999999999999999999 ⟨35230083834513191,51914270048256000,89⟩ := by
  apply A362809Fast.closePiece _ 39 _ (by decide +kernel) [⟨3135477461271673999,4672284304343040000,127⟩] (allClosedCons piece148 (allClosedNil _))
  decide +kernel

theorem piece151 : Closed 999999999999999999999999 ⟨33532248468994483,49442161950720000,83⟩ := by
  apply A362809Fast.closePiece _ 38 _ (by decide +kernel) [⟨2783176622926542089,4153141603860480000,199⟩,⟨2984370113740508987,4449794575564800000,157⟩,⟨3252628101492464851,4845331871170560000,107⟩] (allClosedCons piece145 (allClosedCons piece146 (allClosedCons piece147 (allClosedNil _))))
  decide +kernel

theorem piece152 : Closed 999999999999999999999999 ⟨424458841379677,618027024384000,79⟩ := by
  apply A362809Fast.closePiece _ 36 _ (by decide +kernel) [⟨33532248468994483,49442161950720000,83⟩,⟨35230083834513191,51914270048256000,89⟩,⟨424458841379677,618027024384000,97⟩] (allClosedCons piece151 (allClosedCons piece150 (allClosedCons piece149 (allClosedNil _))))
  decide +kernel

theorem piece153 : Closed 999999999999999999999999 ⟨2945722776522006871,4390463981223936000,137⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece154 : Closed 999999999999999999999999 ⟨3094873296852235067,4609987180285132800,107⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece155 : Closed 999999999999999999999999 ⟨510789453185713,741632429260800,83⟩ := by
  apply A362809Fast.closePiece _ 28 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece156 : Closed 999999999999999999999999 ⟨37287630082557049,54880799765299200,79⟩ := by
  apply A362809Fast.closePiece _ 39 _ (by decide +kernel) [⟨2945722776522006871,4390463981223936000,137⟩,⟨3094873296852235067,4609987180285132800,107⟩] (allClosedCons piece153 (allClosedCons piece154 (allClosedNil _)))
  decide +kernel

theorem piece157 : Closed 999999999999999999999999 ⟨525177888486719,762233330073600,83⟩ := by
  apply A362809Fast.closePiece _ 27 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece158 : Closed 999999999999999999999999 ⟨568343194389737,824036032512000,83⟩ := by
  apply A362809Fast.closePiece _ 23 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece159 : Closed 999999999999999999999999 ⟨525177888486719,762233330073600,79⟩ := by
  apply A362809Fast.closePiece _ 35 _ (by decide +kernel) [⟨525177888486719,762233330073600,83⟩] (allClosedCons piece157 (allClosedNil _))
  decide +kernel

theorem piece160 : Closed 999999999999999999999999 ⟨510789453185713,741632429260800,73⟩ := by
  apply A362809Fast.closePiece _ 39 _ (by decide +kernel) [⟨37287630082557049,54880799765299200,79⟩,⟨510789453185713,741632429260800,83⟩] (allClosedCons piece156 (allClosedCons piece155 (allClosedNil _)))
  decide +kernel

theorem piece161 : Closed 999999999999999999999999 ⟨424458841379677,618027024384000,61⟩ := by
  apply A362809Fast.closePiece _ 37 _ (by decide +kernel) [⟨2199970174870865891,3292847985917952000,137⟩,⟨2380789641298608293,3559835660451840000,89⟩,⟨2501335952250436561,3737827443474432000,169⟩,⟨30136577737957067,44497945755648000,89⟩,⟨2447854138236597259,3658719984353280000,199⟩,⟨2571796119919462943,3841655983570944000,113⟩,⟨2757709092443761469,4116059982397440000,229⟩,⟨3005593055809492837,4481931980832768000,157⟩,⟨30985495420716421,45733999804416000,103⟩,⟨424458841379677,618027024384000,79⟩] (allClosedCons piece126 (allClosedCons piece129 (allClosedCons piece131 (allClosedCons piece136 (allClosedCons piece138 (allClosedCons piece140 (allClosedCons piece141 (allClosedCons piece142 (allClosedCons piece144 (allClosedCons piece152 (allClosedNil _)))))))))))
  decide +kernel

theorem piece162 : Closed 999999999999999999999999 ⟨7194217650503,10300450406400,61⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [⟨510789453185713,741632429260800,73⟩,⟨525177888486719,762233330073600,79⟩,⟨568343194389737,824036032512000,83⟩] (allClosedCons piece160 (allClosedCons piece159 (allClosedCons piece158 (allClosedNil _))))
  decide +kernel

theorem piece163 : Closed 999999999999999999999999 ⟨381293535476659,556224321945600,59⟩ := by
  apply A362809Fast.closePiece _ 38 _ (by decide +kernel) [⟨2182142903532919457,3270599013040128000,139⟩,⟨22496318593122881,33373459316736000,103⟩,⟨27071841018842789,40048151180083200,73⟩,⟨2198919819093892453,3292847985917952000,137⟩,⟨2310257531453076881,3457490385213849600,113⟩,⟨2477264099991853523,3704453984157696000,97⟩,⟨2699939524710222379,4033738782749491200,139⟩,⟨2978283805608183449,4445344780989235200,229⟩,⟨3033952661787775663,4527665980637184000,221⟩,⟨27834428089796107,41160599823974400,113⟩,⟨381293535476659,556224321945600,79⟩] (allClosedCons piece55 (allClosedCons piece71 (allClosedCons piece123 (allClosedCons piece93 (allClosedCons piece96 (allClosedCons piece105 (allClosedCons piece100 (allClosedCons piece101 (allClosedCons piece102 (allClosedCons piece104 (allClosedCons piece122 (allClosedNil _))))))))))))
  decide +kernel

theorem piece164 : Closed 999999999999999999999999 ⟨20208557380262927,29490189513523200,59⟩ := by
  apply A362809Fast.closePiece _ 30 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece165 : Closed 999999999999999999999999 ⟨338128229573641,484335761817600,59⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece166 : Closed 999999999999999999999999 ⟨17920796167402973,26154131138150400,59⟩ := by
  apply A362809Fast.closePiece _ 30 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece167 : Closed 999999999999999999999999 ⟨2480817431237359409,3704453984157696000,269⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece168 : Closed 999999999999999999999999 ⟨2480817431237359409,3704453984157696000,83⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨2480817431237359409,3704453984157696000,269⟩] (allClosedCons piece167 (allClosedNil _))
  decide +kernel

theorem piece169 : Closed 999999999999999999999999 ⟨2684720233804813607,4004815118008320000,179⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece170 : Closed 999999999999999999999999 ⟨2820655435516449739,4205055873908736000,149⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece171 : Closed 999999999999999999999999 ⟨3024558238083903937,4505417007759360000,107⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece172 : Closed 999999999999999999999999 ⟨2760346155883822441,4116059982397440000,157⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece173 : Closed 999999999999999999999999 ⟨2900110518207053957,4321862981517312000,127⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece174 : Closed 999999999999999999999999 ⟨34941090580807879,51450749779968000,89⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece175 : Closed 999999999999999999999999 ⟨478645076449423,695280402432000,89⟩ := by
  apply A362809Fast.closePiece _ 23 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece176 : Closed 999999999999999999999999 ⟨37812961039504417,55622432194560000,83⟩ := by
  apply A362809Fast.closePiece _ 39 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece177 : Closed 999999999999999999999999 ⟨33983800427909033,50060188975104000,73⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨2480817431237359409,3704453984157696000,83⟩,⟨2684720233804813607,4004815118008320000,179⟩,⟨2820655435516449739,4205055873908736000,149⟩,⟨3024558238083903937,4505417007759360000,107⟩] (allClosedCons piece168 (allClosedCons piece169 (allClosedCons piece170 (allClosedCons piece171 (allClosedNil _)))))
  decide +kernel

theorem piece178 : Closed 999999999999999999999999 ⟨575996617422187,834336482918400,79⟩ := by
  apply A362809Fast.closePiece _ 26 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece179 : Closed 999999999999999999999999 ⟨592221874250981,857512496332800,79⟩ := by
  apply A362809Fast.closePiece _ 25 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece180 : Closed 999999999999999999999999 ⟨575996617422187,834336482918400,73⟩ := by
  apply A362809Fast.closePiece _ 34 _ (by decide +kernel) [⟨575996617422187,834336482918400,79⟩] (allClosedCons piece178 (allClosedNil _))
  decide +kernel

theorem piece181 : Closed 999999999999999999999999 ⟨478645076449423,695280402432000,61⟩ := by
  apply A362809Fast.closePiece _ 35 _ (by decide +kernel) [⟨33983800427909033,50060188975104000,73⟩,⟨2760346155883822441,4116059982397440000,157⟩,⟨2900110518207053957,4321862981517312000,127⟩,⟨34941090580807879,51450749779968000,89⟩,⟨37812961039504417,55622432194560000,83⟩,⟨478645076449423,695280402432000,89⟩] (allClosedCons piece177 (allClosedCons piece172 (allClosedCons piece173 (allClosedCons piece174 (allClosedCons piece176 (allClosedCons piece175 (allClosedNil _)))))))
  decide +kernel

theorem piece182 : Closed 999999999999999999999999 ⟨641203781658661,927040536576000,79⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece183 : Closed 999999999999999999999999 ⟨9031039178291,12875563008000,73⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece184 : Closed 999999999999999999999999 ⟨9031039178291,12875563008000,61⟩ := by
  apply A362809Fast.closePiece _ 29 _ (by decide +kernel) [⟨641203781658661,927040536576000,79⟩,⟨9031039178291,12875563008000,73⟩] (allClosedCons piece182 (allClosedCons piece183 (allClosedNil _)))
  decide +kernel

theorem piece185 : Closed 999999999999999999999999 ⟨8112628414397,11588006707200,59⟩ := by
  apply A362809Fast.closePiece _ 22 _ (by decide +kernel) [⟨478645076449423,695280402432000,61⟩,⟨575996617422187,834336482918400,73⟩,⟨592221874250981,857512496332800,79⟩] (allClosedCons piece181 (allClosedCons piece180 (allClosedCons piece179 (allClosedNil _))))
  decide +kernel

theorem piece186 : Closed 999999999999999999999999 ⟨153068460649,214592716800,59⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [⟨9031039178291,12875563008000,61⟩] (allClosedCons piece184 (allClosedNil _))
  decide +kernel

theorem piece187 : Closed 999999999999999999999999 ⟨7194217650503,10300450406400,53⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [⟨381293535476659,556224321945600,59⟩,⟨20208557380262927,29490189513523200,59⟩,⟨424458841379677,618027024384000,61⟩,⟨7194217650503,10300450406400,61⟩] (allClosedCons piece163 (allClosedCons piece164 (allClosedCons piece161 (allClosedCons piece162 (allClosedNil _)))))
  decide +kernel

theorem piece188 : Closed 999999999999999999999999 ⟨153068460649,214592716800,53⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨8112628414397,11588006707200,59⟩,⟨153068460649,214592716800,59⟩] (allClosedCons piece185 (allClosedCons piece186 (allClosedNil _)))
  decide +kernel

theorem piece189 : Closed 999999999999999999999999 ⟨309351358971629,443153468620800,59⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece190 : Closed 999999999999999999999999 ⟨16395622025496337,23930287305523200,59⟩ := by
  apply A362809Fast.closePiece _ 30 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece191 : Closed 999999999999999999999999 ⟨348843021819071,498547652198400,59⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece192 : Closed 999999999999999999999999 ⟨14539513871666563,20837445389107200,53⟩ := by
  apply A362809Fast.closePiece _ 22 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece193 : Closed 999999999999999999999999 ⟨13302108435780047,19055833251840000,59⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece194 : Closed 999999999999999999999999 ⟨2711591145771067261,4041222528172032000,131⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece195 : Closed 999999999999999999999999 ⟨2934461650902935803,4368889219645440000,83⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece196 : Closed 999999999999999999999999 ⟨523170199840067,758487711744000,83⟩ := by
  apply A362809Fast.closePiece _ 23 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece197 : Closed 999999999999999999999999 ⟨38191424588324891,56128090669056000,79⟩ := by
  apply A362809Fast.closePiece _ 39 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece198 : Closed 999999999999999999999999 ⟨37145084188644757,54611115245568000,73⟩ := by
  apply A362809Fast.closePiece _ 38 _ (by decide +kernel) [⟨2711591145771067261,4041222528172032000,131⟩,⟨2934461650902935803,4368889219645440000,83⟩] (allClosedCons piece194 (allClosedCons piece195 (allClosedNil _)))
  decide +kernel

theorem piece199 : Closed 999999999999999999999999 ⟨629577698112623,910185254092800,79⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece200 : Closed 999999999999999999999999 ⟨8867291522713,12641461862400,73⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece201 : Closed 999999999999999999999999 ⟨523170199840067,758487711744000,61⟩ := by
  apply A362809Fast.closePiece _ 33 _ (by decide +kernel) [⟨37145084188644757,54611115245568000,73⟩,⟨38191424588324891,56128090669056000,79⟩,⟨523170199840067,758487711744000,83⟩] (allClosedCons piece198 (allClosedCons piece197 (allClosedCons piece196 (allClosedNil _))))
  decide +kernel

theorem piece202 : Closed 999999999999999999999999 ⟨700850645068769,1011316948992000,73⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece203 : Closed 999999999999999999999999 ⟨167307387221,234101145600,59⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [⟨700850645068769,1011316948992000,73⟩] (allClosedCons piece202 (allClosedNil _))
  decide +kernel

theorem piece204 : Closed 999999999999999999999999 ⟨8867291522713,12641461862400,59⟩ := by
  apply A362809Fast.closePiece _ 30 _ (by decide +kernel) [⟨523170199840067,758487711744000,61⟩,⟨629577698112623,910185254092800,79⟩,⟨8867291522713,12641461862400,73⟩] (allClosedCons piece201 (allClosedCons piece199 (allClosedCons piece200 (allClosedNil _))))
  decide +kernel

theorem piece205 : Closed 999999999999999999999999 ⟨188665777079,263363788800,59⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece206 : Closed 999999999999999999999999 ⟨7863447199387,11007630950400,53⟩ := by
  apply A362809Fast.closePiece _ 14 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece207 : Closed 999999999999999999999999 ⟨283023583740001,396996526080000,47⟩ := by
  apply A362809Fast.closePiece _ 25 _ (by decide +kernel) [⟨13302108435780047,19055833251840000,59⟩] (allClosedCons piece193 (allClosedNil _))
  decide +kernel

theorem piece208 : Closed 999999999999999999999999 ⟨6581943807907,9232363929600,47⟩ := by
  apply A362809Fast.closePiece _ 22 _ (by decide +kernel) [⟨16395622025496337,23930287305523200,59⟩,⟨309351358971629,443153468620800,59⟩,⟨14539513871666563,20837445389107200,53⟩,⟨348843021819071,498547652198400,59⟩] (allClosedCons piece190 (allClosedCons piece189 (allClosedCons piece192 (allClosedCons piece191 (allClosedNil _)))))
  decide +kernel

theorem piece209 : Closed 999999999999999999999999 ⟨3559731643,4877107200,47⟩ := by
  apply A362809Fast.closePiece _ 14 _ (by decide +kernel) [⟨8867291522713,12641461862400,59⟩,⟨167307387221,234101145600,59⟩,⟨7863447199387,11007630950400,53⟩,⟨188665777079,263363788800,59⟩] (allClosedCons piece204 (allClosedCons piece203 (allClosedCons piece206 (allClosedCons piece205 (allClosedNil _)))))
  decide +kernel

end A362809QCert24
