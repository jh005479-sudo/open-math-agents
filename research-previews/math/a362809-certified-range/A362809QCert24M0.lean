import A362809FastCertificate

namespace A362809QCert24
open A362809FactorSearch

set_option maxHeartbeats 18000000
set_option maxRecDepth 64000

theorem piece0 : Closed 999999999999999999999999 ⟨521990850067546171,782607620977459200,1217⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece1 : Closed 999999999999999999999999 ⟨521990850067546171,782607620977459200,1031⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨521990850067546171,782607620977459200,1217⟩] (allClosedCons piece0 (allClosedNil _))
  decide +kernel

theorem piece2 : Closed 999999999999999999999999 ⟨521990850067546171,782607620977459200,857⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨521990850067546171,782607620977459200,1031⟩] (allClosedCons piece1 (allClosedNil _))
  decide +kernel

theorem piece3 : Closed 999999999999999999999999 ⟨521990850067546171,782607620977459200,677⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨521990850067546171,782607620977459200,857⟩] (allClosedCons piece2 (allClosedNil _))
  decide +kernel

theorem piece4 : Closed 999999999999999999999999 ⟨521990850067546171,782607620977459200,499⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨521990850067546171,782607620977459200,677⟩] (allClosedCons piece3 (allClosedNil _))
  decide +kernel

theorem piece5 : Closed 999999999999999999999999 ⟨521990850067546171,782607620977459200,317⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨521990850067546171,782607620977459200,499⟩] (allClosedCons piece4 (allClosedNil _))
  decide +kernel

theorem piece6 : Closed 999999999999999999999999 ⟨521990850067546171,782607620977459200,139⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨521990850067546171,782607620977459200,317⟩] (allClosedCons piece5 (allClosedNil _))
  decide +kernel

theorem piece7 : Closed 999999999999999999999999 ⟨581084153848777813,869564023308288000,661⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece8 : Closed 999999999999999999999999 ⟨581084153848777813,869564023308288000,487⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨581084153848777813,869564023308288000,661⟩] (allClosedCons piece7 (allClosedNil _))
  decide +kernel

theorem piece9 : Closed 999999999999999999999999 ⟨581084153848777813,869564023308288000,307⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨581084153848777813,869564023308288000,487⟩] (allClosedCons piece8 (allClosedNil _))
  decide +kernel

theorem piece10 : Closed 999999999999999999999999 ⟨581084153848777813,869564023308288000,127⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨581084153848777813,869564023308288000,307⟩] (allClosedCons piece9 (allClosedNil _))
  decide +kernel

theorem piece11 : Closed 999999999999999999999999 ⟨699270761411241097,1043476827969945600,199⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece12 : Closed 999999999999999999999999 ⟨778061833119549953,1159418697744384000,127⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece13 : Closed 999999999999999999999999 ⟨817457368973704381,1217389632631603200,97⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece14 : Closed 999999999999999999999999 ⟨9848883963538607,14492733721804800,73⟩ := by
  apply A362809Fast.closePiece _ 39 _ (by decide +kernel) [⟨778061833119549953,1159418697744384000,127⟩,⟨817457368973704381,1217389632631603200,97⟩] (allClosedCons piece12 (allClosedCons piece13 (allClosedNil _)))
  decide +kernel

theorem piece15 : Closed 999999999999999999999999 ⟨655265109659260087,978259526221824000,241⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece16 : Closed 999999999999999999999999 ⟨788539369250974003,1173911431466188800,79⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece17 : Closed 999999999999999999999999 ⟨655265109659260087,978259526221824000,61⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨655265109659260087,978259526221824000,241⟩] (allClosedCons piece15 (allClosedNil _))
  decide +kernel

theorem piece18 : Closed 999999999999999999999999 ⟨209550722628481,301931952537600,61⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece19 : Closed 999999999999999999999999 ⟨12363492635080379,18115917152256000,61⟩ := by
  apply A362809Fast.closePiece _ 33 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece20 : Closed 999999999999999999999999 ⟨11106188299309493,16304325437030400,59⟩ := by
  apply A362809Fast.closePiece _ 36 _ (by decide +kernel) [⟨655265109659260087,978259526221824000,61⟩,⟨788539369250974003,1173911431466188800,79⟩] (allClosedCons piece17 (allClosedCons piece16 (allClosedNil _)))
  decide +kernel

theorem piece21 : Closed 999999999999999999999999 ⟨209550722628481,301931952537600,53⟩ := by
  apply A362809Fast.closePiece _ 28 _ (by decide +kernel) [⟨11106188299309493,16304325437030400,59⟩,⟨12363492635080379,18115917152256000,61⟩,⟨209550722628481,301931952537600,61⟩] (allClosedCons piece20 (allClosedCons piece19 (allClosedCons piece18 (allClosedNil _))))
  decide +kernel

theorem piece22 : Closed 999999999999999999999999 ⟨9010681073024683,12989936048947200,61⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece23 : Closed 999999999999999999999999 ⟨477566096870308199,701456546643148800,59⟩ := by
  apply A362809Fast.closePiece _ 30 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece24 : Closed 999999999999999999999999 ⟨423502010432160101,623516930349465600,53⟩ := by
  apply A362809Fast.closePiece _ 35 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece25 : Closed 999999999999999999999999 ⟨716220003581051723,1067192210423808000,113⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece26 : Closed 999999999999999999999999 ⟨12139322094594097,17786536840396800,61⟩ := by
  apply A362809Fast.closePiece _ 33 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece27 : Closed 999999999999999999999999 ⟨13513584973227391,19762818711552000,61⟩ := by
  apply A362809Fast.closePiece _ 27 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece28 : Closed 999999999999999999999999 ⟨229043813105549,329380311859200,59⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [⟨13513584973227391,19762818711552000,61⟩] (allClosedCons piece27 (allClosedNil _))
  decide +kernel

theorem piece29 : Closed 999999999999999999999999 ⟨15238723480447909,22233171050496000,61⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece30 : Closed 999999999999999999999999 ⟨258283448821151,370552850841600,59⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨15238723480447909,22233171050496000,61⟩] (allClosedCons piece29 (allClosedNil _))
  decide +kernel

theorem piece31 : Closed 999999999999999999999999 ⟨4873272619267,6862089830400,53⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [⟨258283448821151,370552850841600,59⟩] (allClosedCons piece30 (allClosedNil _))
  decide +kernel

theorem piece32 : Closed 999999999999999999999999 ⟨209550722628481,301931952537600,47⟩ := by
  apply A362809Fast.closePiece _ 35 _ (by decide +kernel) [⟨521990850067546171,782607620977459200,139⟩,⟨581084153848777813,869564023308288000,127⟩,⟨699270761411241097,1043476827969945600,199⟩,⟨9848883963538607,14492733721804800,73⟩,⟨209550722628481,301931952537600,53⟩] (allClosedCons piece6 (allClosedCons piece10 (allClosedCons piece11 (allClosedCons piece14 (allClosedCons piece21 (allClosedNil _))))))
  decide +kernel

theorem piece33 : Closed 999999999999999999999999 ⟨4873272619267,6862089830400,47⟩ := by
  apply A362809Fast.closePiece _ 26 _ (by decide +kernel) [⟨716220003581051723,1067192210423808000,113⟩,⟨12139322094594097,17786536840396800,61⟩,⟨229043813105549,329380311859200,59⟩,⟨4873272619267,6862089830400,53⟩] (allClosedCons piece25 (allClosedCons piece26 (allClosedCons piece28 (allClosedCons piece31 (allClosedNil _)))))
  decide +kernel

theorem piece34 : Closed 999999999999999999999999 ⟨8591579627767721,12386398910054400,61⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece35 : Closed 999999999999999999999999 ⟨455353720271689213,668865541142937600,59⟩ := by
  apply A362809Fast.closePiece _ 31 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece36 : Closed 999999999999999999999999 ⟨403804242505082887,594547147682611200,53⟩ := by
  apply A362809Fast.closePiece _ 35 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece37 : Closed 999999999999999999999999 ⟨9390796337327509,13512435174604800,59⟩ := by
  apply A362809Fast.closePiece _ 23 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece38 : Closed 999999999999999999999999 ⟨199804177389947,281509066137600,53⟩ := by
  apply A362809Fast.closePiece _ 23 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece39 : Closed 999999999999999999999999 ⟨199804177389947,281509066137600,47⟩ := by
  apply A362809Fast.closePiece _ 31 _ (by decide +kernel) [⟨9390796337327509,13512435174604800,59⟩,⟨199804177389947,281509066137600,53⟩] (allClosedCons piece37 (allClosedCons piece38 (allClosedNil _)))
  decide +kernel

theorem piece40 : Closed 999999999999999999999999 ⟨751157564731346929,1118010887110656000,73⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece41 : Closed 999999999999999999999999 ⟨14172784240214093,20703905316864000,61⟩ := by
  apply A362809Fast.closePiece _ 23 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece42 : Closed 999999999999999999999999 ⟨12731484147988931,18633514785177600,59⟩ := by
  apply A362809Fast.closePiece _ 30 _ (by decide +kernel) [⟨751157564731346929,1118010887110656000,73⟩] (allClosedCons piece40 (allClosedNil _))
  decide +kernel

theorem piece43 : Closed 999999999999999999999999 ⟨240216682037527,345065088614400,59⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [⟨14172784240214093,20703905316864000,61⟩] (allClosedCons piece41 (allClosedNil _))
  decide +kernel

theorem piece44 : Closed 999999999999999999999999 ⟨270882641446573,388198224691200,59⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece45 : Closed 999999999999999999999999 ⟨5110993234841,7188856012800,53⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [⟨270882641446573,388198224691200,59⟩] (allClosedCons piece44 (allClosedNil _))
  decide +kernel

theorem piece46 : Closed 999999999999999999999999 ⟨10329317327613661,14845641198796800,59⟩ := by
  apply A362809Fast.closePiece _ 22 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece47 : Closed 999999999999999999999999 ⟨219772709098163,309284191641600,53⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece48 : Closed 999999999999999999999999 ⟨296081026697417,423488972390400,59⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece49 : Closed 999999999999999999999999 ⟨118860307787,163383091200,47⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [⟨296081026697417,423488972390400,59⟩] (allClosedCons piece48 (allClosedNil _))
  decide +kernel

theorem piece50 : Closed 999999999999999999999999 ⟨219772709098163,309284191641600,47⟩ := by
  apply A362809Fast.closePiece _ 29 _ (by decide +kernel) [⟨10329317327613661,14845641198796800,59⟩,⟨219772709098163,309284191641600,53⟩] (allClosedCons piece46 (allClosedCons piece47 (allClosedNil _)))
  decide +kernel

theorem piece51 : Closed 999999999999999999999999 ⟨199804177389947,281509066137600,43⟩ := by
  apply A362809Fast.closePiece _ 28 _ (by decide +kernel) [⟨403804242505082887,594547147682611200,53⟩,⟨455353720271689213,668865541142937600,59⟩,⟨8591579627767721,12386398910054400,61⟩,⟨199804177389947,281509066137600,47⟩] (allClosedCons piece36 (allClosedCons piece35 (allClosedCons piece34 (allClosedCons piece39 (allClosedNil _)))))
  decide +kernel

theorem piece52 : Closed 999999999999999999999999 ⟨4873272619267,6862089830400,43⟩ := by
  apply A362809Fast.closePiece _ 27 _ (by decide +kernel) [⟨209550722628481,301931952537600,47⟩,⟨423502010432160101,623516930349465600,53⟩,⟨477566096870308199,701456546643148800,59⟩,⟨9010681073024683,12989936048947200,61⟩,⟨4873272619267,6862089830400,47⟩] (allClosedCons piece32 (allClosedCons piece24 (allClosedCons piece23 (allClosedCons piece22 (allClosedCons piece33 (allClosedNil _))))))
  decide +kernel

theorem piece53 : Closed 999999999999999999999999 ⟨2182142903532919457,3270599013040128000,499⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece54 : Closed 999999999999999999999999 ⟨2182142903532919457,3270599013040128000,317⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨2182142903532919457,3270599013040128000,499⟩] (allClosedCons piece53 (allClosedNil _))
  decide +kernel

theorem piece55 : Closed 999999999999999999999999 ⟨2182142903532919457,3270599013040128000,139⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨2182142903532919457,3270599013040128000,317⟩] (allClosedCons piece54 (allClosedNil _))
  decide +kernel

theorem piece56 : Closed 999999999999999999999999 ⟨2407106089464148267,3604333606207488000,463⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece57 : Closed 999999999999999999999999 ⟨2407106089464148267,3604333606207488000,283⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨2407106089464148267,3604333606207488000,463⟩] (allClosedCons piece56 (allClosedNil _))
  decide +kernel

theorem piece58 : Closed 999999999999999999999999 ⟨2452098726650394029,3671080524840960000,461⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece59 : Closed 999999999999999999999999 ⟨2452098726650394029,3671080524840960000,281⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨2452098726650394029,3671080524840960000,461⟩] (allClosedCons piece58 (allClosedNil _))
  decide +kernel

theorem piece60 : Closed 999999999999999999999999 ⟨2857032461326605887,4271802792542208000,409⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece61 : Closed 999999999999999999999999 ⟨2857032461326605887,4271802792542208000,233⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨2857032461326605887,4271802792542208000,409⟩] (allClosedCons piece60 (allClosedNil _))
  decide +kernel

theorem piece62 : Closed 999999999999999999999999 ⟨2947017735699097411,4405296629809152000,397⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece63 : Closed 999999999999999999999999 ⟨2947017735699097411,4405296629809152000,223⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨2947017735699097411,4405296629809152000,397⟩] (allClosedCons piece62 (allClosedNil _))
  decide +kernel

theorem piece64 : Closed 999999999999999999999999 ⟨3126988284444080459,4672284304343040000,337⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece65 : Closed 999999999999999999999999 ⟨3126988284444080459,4672284304343040000,157⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨3126988284444080459,4672284304343040000,337⟩] (allClosedCons piece64 (allClosedNil _))
  decide +kernel

theorem piece66 : Closed 999999999999999999999999 ⟨3351951470375309269,5006018897510400000,277⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece67 : Closed 999999999999999999999999 ⟨3531922019120292317,5273006572044288000,241⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece68 : Closed 999999999999999999999999 ⟨3756885205051521127,5606741165211648000,221⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece69 : Closed 999999999999999999999999 ⟨4026841028168995699,6007222677012480000,181⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

end A362809QCert24
