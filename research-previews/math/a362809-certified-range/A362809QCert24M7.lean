import A362809QCert24M6

namespace A362809QCert24
open A362809FactorSearch

set_option maxHeartbeats 18000000
set_option maxRecDepth 64000

theorem piece490 : Closed 999999999999999999999999 ⟨6481990103103203,9486714824294400,59⟩ := by
  apply A362809Fast.closePiece _ 34 _ (by decide +kernel) [⟨382437416083088977,569202889457664000,73⟩,⟨6481990103103203,9486714824294400,79⟩] (allClosedCons piece484 (allClosedCons piece485 (allClosedNil _)))
  decide +kernel

theorem piece491 : Closed 999999999999999999999999 ⟨343545475464469759,502971565591756800,59⟩ := by
  apply A362809Fast.closePiece _ 36 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece492 : Closed 999999999999999999999999 ⟨5748179902751897,8260615493222400,59⟩ := by
  apply A362809Fast.closePiece _ 25 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece493 : Closed 999999999999999999999999 ⟨8136966299640191,11858393530368000,73⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece494 : Closed 999999999999999999999999 ⟨9791942496177179,14230072236441600,73⟩ := by
  apply A362809Fast.closePiece _ 15 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece495 : Closed 999999999999999999999999 ⟨137914683044749,197639892172800,61⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [⟨9791942496177179,14230072236441600,73⟩] (allClosedCons piece494 (allClosedNil _))
  decide +kernel

theorem piece496 : Closed 999999999999999999999999 ⟨153527666030947,219599880192000,61⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece497 : Closed 999999999999999999999999 ⟨137914683044749,197639892172800,59⟩ := by
  apply A362809Fast.closePiece _ 23 _ (by decide +kernel) [⟨8136966299640191,11858393530368000,73⟩,⟨137914683044749,197639892172800,61⟩] (allClosedCons piece493 (allClosedCons piece495 (allClosedNil _)))
  decide +kernel

theorem piece498 : Closed 999999999999999999999999 ⟨5748179902751897,8260615493222400,53⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨5748179902751897,8260615493222400,59⟩] (allClosedCons piece492 (allClosedNil _))
  decide +kernel

theorem piece499 : Closed 999999999999999999999999 ⟨2602163831033,3659998003200,53⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [⟨137914683044749,197639892172800,59⟩,⟨153527666030947,219599880192000,61⟩] (allClosedCons piece497 (allClosedCons piece496 (allClosedNil _)))
  decide +kernel

theorem piece500 : Closed 999999999999999999999999 ⟨16444808891572826011,24488660675985408000,67⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece501 : Closed 999999999999999999999999 ⟨5258973102517693,7558228603699200,61⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece502 : Closed 999999999999999999999999 ⟨278725574433437729,408144344599756800,59⟩ := by
  apply A362809Fast.closePiece _ 33 _ (by decide +kernel) [⟨16444808891572826011,24488660675985408000,67⟩] (allClosedCons piece500 (allClosedNil _))
  decide +kernel

theorem piece503 : Closed 999999999999999999999999 ⟨111893044734419,157463095910400,53⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece504 : Closed 999999999999999999999999 ⟨8893893397281139,12936429305856000,73⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece505 : Closed 999999999999999999999999 ⟨150743955886121,215607155097600,61⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece506 : Closed 999999999999999999999999 ⟨2844225582757,3992725094400,59⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece507 : Closed 999999999999999999999999 ⟨150743955886121,215607155097600,59⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [⟨8893893397281139,12936429305856000,73⟩,⟨150743955886121,215607155097600,61⟩] (allClosedCons piece504 (allClosedCons piece505 (allClosedNil _)))
  decide +kernel

theorem piece508 : Closed 999999999999999999999999 ⟨60515437931,83181772800,53⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece509 : Closed 999999999999999999999999 ⟨60515437931,83181772800,47⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [⟨150743955886121,215607155097600,59⟩,⟨2844225582757,3992725094400,59⟩,⟨60515437931,83181772800,53⟩] (allClosedCons piece507 (allClosedCons piece506 (allClosedCons piece508 (allClosedNil _))))
  decide +kernel

theorem piece510 : Closed 999999999999999999999999 ⟨111893044734419,157463095910400,47⟩ := by
  apply A362809Fast.closePiece _ 27 _ (by decide +kernel) [⟨278725574433437729,408144344599756800,59⟩,⟨5258973102517693,7558228603699200,61⟩,⟨111893044734419,157463095910400,53⟩] (allClosedCons piece502 (allClosedCons piece501 (allClosedCons piece503 (allClosedNil _))))
  decide +kernel

theorem piece511 : Closed 999999999999999999999999 ⟨15679934059406648057,23350870917513216000,71⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece512 : Closed 999999999999999999999999 ⟨5014369702400591,7207058925158400,61⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece513 : Closed 999999999999999999999999 ⟨265761594227231323,389181181958553600,59⟩ := by
  apply A362809Fast.closePiece _ 33 _ (by decide +kernel) [⟨15679934059406648057,23350870917513216000,71⟩] (allClosedCons piece511 (allClosedNil _))
  decide +kernel

theorem piece514 : Closed 999999999999999999999999 ⟨106688717072353,150147060940800,53⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece515 : Closed 999999999999999999999999 ⟨106688717072353,150147060940800,47⟩ := by
  apply A362809Fast.closePiece _ 28 _ (by decide +kernel) [⟨265761594227231323,389181181958553600,59⟩,⟨5014369702400591,7207058925158400,61⟩,⟨106688717072353,150147060940800,53⟩] (allClosedCons piece513 (allClosedCons piece512 (allClosedCons piece514 (allClosedNil _))))
  decide +kernel

theorem piece516 : Closed 999999999999999999999999 ⟨9327741855685097,13552449748992000,61⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece517 : Closed 999999999999999999999999 ⟨158097319587883,225874162483200,59⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨9327741855685097,13552449748992000,61⟩] (allClosedCons piece516 (allClosedNil _))
  decide +kernel

theorem piece518 : Closed 999999999999999999999999 ⟨2982968294111,4182854860800,53⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨158097319587883,225874162483200,59⟩] (allClosedCons piece517 (allClosedNil _))
  decide +kernel

theorem piece519 : Closed 999999999999999999999999 ⟨63467410513,87142809600,47⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [⟨2982968294111,4182854860800,53⟩] (allClosedCons piece518 (allClosedNil _))
  decide +kernel

theorem piece520 : Closed 999999999999999999999999 ⟨2729098652059,3749121331200,47⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece521 : Closed 999999999999999999999999 ⟨2481132955171,3412433203200,43⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [⟨106688717072353,150147060940800,47⟩] (allClosedCons piece515 (allClosedNil _))
  decide +kernel

theorem piece522 : Closed 999999999999999999999999 ⟨60515437931,83181772800,43⟩ := by
  apply A362809Fast.closePiece _ 27 _ (by decide +kernel) [⟨6481990103103203,9486714824294400,59⟩,⟨343545475464469759,502971565591756800,59⟩,⟨7215800303454509,10540794249216000,61⟩,⟨122301700058551,175679904153600,61⟩,⟨5748179902751897,8260615493222400,53⟩,⟨2602163831033,3659998003200,53⟩,⟨111893044734419,157463095910400,47⟩,⟨60515437931,83181772800,47⟩] (allClosedCons piece490 (allClosedCons piece491 (allClosedCons piece489 (allClosedCons piece488 (allClosedCons piece498 (allClosedCons piece499 (allClosedCons piece510 (allClosedCons piece509 (allClosedNil _)))))))))
  decide +kernel

theorem piece523 : Closed 999999999999999999999999 ⟨2020625232379,2786589388800,41⟩ := by
  apply A362809Fast.closePiece _ 22 _ (by decide +kernel) [⟨82845634527539,117036754329600,43⟩,⟨86886884992297,122609933107200,47⟩,⟨2020625232379,2786589388800,47⟩] (allClosedCons piece483 (allClosedCons piece481 (allClosedCons piece482 (allClosedNil _))))
  decide +kernel

theorem piece524 : Closed 999999999999999999999999 ⟨2568214670353709,3631796782790400,43⟩ := by
  apply A362809Fast.closePiece _ 22 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece525 : Closed 999999999999999999999999 ⟨11855559898575758287,17663077163483136000,107⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece526 : Closed 999999999999999999999999 ⟨3791352701815081,5451567025766400,61⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece527 : Closed 999999999999999999999999 ⟨200941693196199293,294384619391385600,59⟩ := by
  apply A362809Fast.closePiece _ 34 _ (by decide +kernel) [⟨11855559898575758287,17663077163483136000,107⟩] (allClosedCons piece525 (allClosedNil _))
  decide +kernel

theorem piece528 : Closed 999999999999999999999999 ⟨80667078762023,113574313036800,53⟩ := by
  apply A362809Fast.closePiece _ 22 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece529 : Closed 999999999999999999999999 ⟨1875978575861,2581234387200,47⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece530 : Closed 999999999999999999999999 ⟨1875978575861,2581234387200,43⟩ := by
  apply A362809Fast.closePiece _ 30 _ (by decide +kernel) [⟨200941693196199293,294384619391385600,59⟩,⟨3791352701815081,5451567025766400,61⟩,⟨80667078762023,113574313036800,53⟩,⟨1875978575861,2581234387200,47⟩] (allClosedCons piece527 (allClosedCons piece526 (allClosedCons piece528 (allClosedCons piece529 (allClosedNil _)))))
  decide +kernel

theorem piece531 : Closed 999999999999999999999999 ⟨45755575021,61457961600,41⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [⟨1875978575861,2581234387200,43⟩] (allClosedCons piece530 (allClosedNil _))
  decide +kernel

theorem piece532 : Closed 999999999999999999999999 ⟨5401000883230849,7724425785753600,53⟩ := by
  apply A362809Fast.closePiece _ 25 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece533 : Closed 999999999999999999999999 ⟨2672439823469,3657398572800,43⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [⟨5401000883230849,7724425785753600,53⟩] (allClosedCons piece532 (allClosedNil _))
  decide +kernel

theorem piece534 : Closed 999999999999999999999999 ⟨12336690841389967,17787590295552000,61⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece535 : Closed 999999999999999999999999 ⟨209096454938813,296459838259200,59⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨12336690841389967,17787590295552000,61⟩] (allClosedCons piece534 (allClosedNil _))
  decide +kernel

theorem piece536 : Closed 999999999999999999999999 ⟨3945216130921,5489997004800,53⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨209096454938813,296459838259200,59⟩] (allClosedCons piece535 (allClosedNil _))
  decide +kernel

theorem piece537 : Closed 999999999999999999999999 ⟨83940768743,114374937600,47⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨3945216130921,5489997004800,53⟩] (allClosedCons piece536 (allClosedNil _))
  decide +kernel

theorem piece538 : Closed 999999999999999999999999 ⟨1952110901,2599430400,43⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨83940768743,114374937600,47⟩] (allClosedCons piece537 (allClosedNil _))
  decide +kernel

theorem piece539 : Closed 999999999999999999999999 ⟨47612461,61891200,37⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨2672439823469,3657398572800,43⟩,⟨1952110901,2599430400,43⟩] (allClosedCons piece533 (allClosedCons piece538 (allClosedNil _)))
  decide +kernel

theorem piece540 : Closed 999999999999999999999999 ⟨1475986291,1980518400,37⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [⟨2020625232379,2786589388800,41⟩,⟨60515437931,83181772800,43⟩,⟨2481132955171,3412433203200,43⟩,⟨63467410513,87142809600,47⟩,⟨2729098652059,3749121331200,47⟩] (allClosedCons piece523 (allClosedCons piece522 (allClosedCons piece521 (allClosedCons piece519 (allClosedCons piece520 (allClosedNil _))))))
  decide +kernel

theorem piece541 : Closed 999999999999999999999999 ⟨1241304470731,1667596492800,37⟩ := by
  apply A362809Fast.closePiece _ 15 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece542 : Closed 999999999999999999999999 ⟨2856746018191,3901225144320,43⟩ := by
  apply A362809Fast.closePiece _ 23 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece543 : Closed 999999999999999999999999 ⟨89729787277,121999933440,47⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece544 : Closed 999999999999999999999999 ⟨1641809,2063040,31⟩ := by
  apply A362809Fast.closePiece _ 15 _ (by decide +kernel) [⟨2856746018191,3901225144320,43⟩,⟨89729787277,121999933440,47⟩] (allClosedCons piece542 (allClosedCons piece543 (allClosedNil _)))
  decide +kernel

theorem piece545 : Closed 999999999999999999999999 ⟨47612461,61891200,31⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [⟨1475986291,1980518400,37⟩,⟨2568214670353709,3631796782790400,43⟩,⟨45755575021,61457961600,41⟩,⟨47612461,61891200,37⟩] (allClosedCons piece540 (allClosedCons piece524 (allClosedCons piece531 (allClosedCons piece539 (allClosedNil _)))))
  decide +kernel

theorem piece546 : Closed 999999999999999999999999 ⟨1905449594133397,2696721881011200,43⟩ := by
  apply A362809Fast.closePiece _ 23 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece547 : Closed 999999999999999999999999 ⟨8796060569911046471,13115383244587008000,157⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece548 : Closed 999999999999999999999999 ⟨165963406979453707,242877467492352000,61⟩ := by
  apply A362809Fast.closePiece _ 29 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece549 : Closed 999999999999999999999999 ⟨149085772371373669,218589720743116800,59⟩ := by
  apply A362809Fast.closePiece _ 37 _ (by decide +kernel) [⟨8796060569911046471,13115383244587008000,157⟩] (allClosedCons piece547 (allClosedNil _))
  decide +kernel

theorem piece550 : Closed 999999999999999999999999 ⟨59849768113759,84332453990400,53⟩ := by
  apply A362809Fast.closePiece _ 23 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece551 : Closed 999999999999999999999999 ⟨1391855072413,1916646681600,47⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece552 : Closed 999999999999999999999999 ⟨1391855072413,1916646681600,43⟩ := by
  apply A362809Fast.closePiece _ 24 _ (by decide +kernel) [⟨149085772371373669,218589720743116800,59⟩,⟨165963406979453707,242877467492352000,61⟩,⟨59849768113759,84332453990400,53⟩,⟨1391855072413,1916646681600,47⟩] (allClosedCons piece549 (allClosedCons piece548 (allClosedCons piece550 (allClosedCons piece551 (allClosedNil _)))))
  decide +kernel

theorem piece553 : Closed 999999999999999999999999 ⟨33947684693,45634444800,43⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece554 : Closed 999999999999999999999999 ⟨1440705790686227,1992444068336400,41⟩ := by
  apply A362809Fast.closePiece _ 14 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece555 : Closed 999999999999999999999999 ⟨33947684693,45634444800,37⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [⟨1905449594133397,2696721881011200,43⟩,⟨1391855072413,1916646681600,43⟩,⟨33947684693,45634444800,43⟩] (allClosedCons piece546 (allClosedCons piece552 (allClosedCons piece553 (allClosedNil _))))
  decide +kernel

theorem piece556 : Closed 999999999999999999999999 ⟨1095086603,1426076400,31⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨33947684693,45634444800,37⟩,⟨1440705790686227,1992444068336400,41⟩] (allClosedCons piece555 (allClosedCons piece554 (allClosedNil _)))
  decide +kernel

theorem piece557 : Closed 999999999999999999999999 ⟨1068910747928491,1476892376064000,41⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece558 : Closed 999999999999999999999999 ⟨868516961,1093411200,29⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [⟨1068910747928491,1476892376064000,41⟩] (allClosedCons piece557 (allClosedNil _))
  decide +kernel

theorem piece559 : Closed 999999999999999999999999 ⟨37761607,47535880,29⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨1095086603,1426076400,31⟩] (allClosedCons piece556 (allClosedNil _))
  decide +kernel

end A362809QCert24
