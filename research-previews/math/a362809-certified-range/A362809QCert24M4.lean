import A362809QCert24M3

namespace A362809QCert24
open A362809FactorSearch

set_option maxHeartbeats 18000000
set_option maxRecDepth 64000

theorem piece280 : Closed 999999999999999999999999 ⟨6050337044073023,8672979242188800,53⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [⟨320667863335870219,468340879078195200,59⟩] (allClosedCons piece279 (allClosedNil _))
  decide +kernel

theorem piece281 : Closed 999999999999999999999999 ⟨2993734311763,4106524262400,43⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [⟨6050337044073023,8672979242188800,53⟩] (allClosedCons piece280 (allClosedNil _))
  decide +kernel

theorem piece282 : Closed 999999999999999999999999 ⟨99961518848867,137568562790400,41⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece283 : Closed 999999999999999999999999 ⟨339616688397883,483091124060160,53⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece284 : Closed 999999999999999999999999 ⟨168043883423,228736327680,43⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [⟨339616688397883,483091124060160,53⟩] (allClosedCons piece283 (allClosedNil _))
  decide +kernel

theorem piece285 : Closed 999999999999999999999999 ⟨122749367,162570240,43⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece286 : Closed 999999999999999999999999 ⟨4098631303,5446103040,41⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [⟨168043883423,228736327680,43⟩] (allClosedCons piece284 (allClosedNil _))
  decide +kernel

theorem piece287 : Closed 999999999999999999999999 ⟨127057570393,168999384960,41⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece288 : Closed 999999999999999999999999 ⟨92810497,120113280,37⟩ := by
  apply A362809Fast.closePiece _ 15 _ (by decide +kernel) [⟨127057570393,168999384960,41⟩] (allClosedCons piece287 (allClosedNil _))
  decide +kernel

theorem piece289 : Closed 999999999999999999999999 ⟨2355416453,3055449600,31⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [⟨99961518848867,137568562790400,41⟩,⟨2993734311763,4106524262400,43⟩] (allClosedCons piece282 (allClosedCons piece281 (allClosedNil _)))
  decide +kernel

theorem piece290 : Closed 999999999999999999999999 ⟨2800733,3628800,31⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [⟨86822723,116121600,37⟩,⟨2691504413,3603398400,37⟩,⟨3834203477,5105721600,41⟩,⟨114830053,152409600,43⟩] (allClosedCons piece278 (allClosedCons piece277 (allClosedCons piece276 (allClosedCons piece275 (allClosedNil _)))))
  decide +kernel

theorem piece291 : Closed 999999999999999999999999 ⟨13364935538521889699,20036204370395136000,97⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece292 : Closed 999999999999999999999999 ⟨226524331161387961,333936739506585600,73⟩ := by
  apply A362809Fast.closePiece _ 34 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece293 : Closed 999999999999999999999999 ⟨226524331161387961,333936739506585600,71⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨226524331161387961,333936739506585600,73⟩] (allClosedCons piece292 (allClosedNil _))
  decide +kernel

theorem piece294 : Closed 999999999999999999999999 ⟨15071097522162982001,22540729916694528000,79⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece295 : Closed 999999999999999999999999 ⟨284360330606848717,417420924383232000,61⟩ := by
  apply A362809Fast.closePiece _ 35 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece296 : Closed 999999999999999999999999 ⟨255442330884118339,375678831944908800,59⟩ := by
  apply A362809Fast.closePiece _ 39 _ (by decide +kernel) [⟨15071097522162982001,22540729916694528000,79⟩] (allClosedCons piece294 (allClosedNil _))
  decide +kernel

theorem piece297 : Closed 999999999999999999999999 ⟨16473060082364189629,24589887181848576000,67⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece298 : Closed 999999999999999999999999 ⟨5268007701427627,7589471352422400,59⟩ := by
  apply A362809Fast.closePiece _ 34 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece299 : Closed 999999999999999999999999 ⟨112085270243141,158113986508800,53⟩ := by
  apply A362809Fast.closePiece _ 27 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece300 : Closed 999999999999999999999999 ⟨112085270243141,158113986508800,47⟩ := by
  apply A362809Fast.closePiece _ 38 _ (by decide +kernel) [⟨16473060082364189629,24589887181848576000,67⟩,⟨5268007701427627,7589471352422400,59⟩,⟨112085270243141,158113986508800,53⟩] (allClosedCons piece297 (allClosedCons piece298 (allClosedCons piece299 (allClosedNil _))))
  decide +kernel

theorem piece301 : Closed 999999999999999999999999 ⟨17276623988820979367,25760834190508032000,61⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece302 : Closed 999999999999999999999999 ⟨5524983686863121,7950874750156800,59⟩ := by
  apply A362809Fast.closePiece _ 30 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece303 : Closed 999999999999999999999999 ⟨5524983686863121,7950874750156800,53⟩ := by
  apply A362809Fast.closePiece _ 36 _ (by decide +kernel) [⟨17276623988820979367,25760834190508032000,61⟩,⟨5524983686863121,7950874750156800,59⟩] (allClosedCons piece301 (allClosedCons piece302 (allClosedNil _)))
  decide +kernel

theorem piece304 : Closed 999999999999999999999999 ⟨117552844401343,165643223961600,47⟩ := by
  apply A362809Fast.closePiece _ 25 _ (by decide +kernel) [⟨5524983686863121,7950874750156800,53⟩] (allClosedCons piece303 (allClosedNil _))
  decide +kernel

theorem piece305 : Closed 999999999999999999999999 ⟨112085270243141,158113986508800,43⟩ := by
  apply A362809Fast.closePiece _ 27 _ (by decide +kernel) [⟨13364935538521889699,20036204370395136000,97⟩,⟨226524331161387961,333936739506585600,71⟩,⟨255442330884118339,375678831944908800,59⟩,⟨284360330606848717,417420924383232000,61⟩,⟨112085270243141,158113986508800,47⟩] (allClosedCons piece291 (allClosedCons piece293 (allClosedCons piece296 (allClosedCons piece295 (allClosedCons piece300 (allClosedNil _))))))
  decide +kernel

theorem piece306 : Closed 999999999999999999999999 ⟨2733787079101,3764618726400,43⟩ := by
  apply A362809Fast.closePiece _ 22 _ (by decide +kernel) [⟨117552844401343,165643223961600,47⟩] (allClosedCons piece304 (allClosedNil _))
  decide +kernel

theorem piece307 : Closed 999999999999999999999999 ⟨8769751315963157,12816335418163200,73⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece308 : Closed 999999999999999999999999 ⟨9762553351732571,14240372686848000,61⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece309 : Closed 999999999999999999999999 ⟨165467005961569,237339544780800,59⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [⟨9762553351732571,14240372686848000,61⟩] (allClosedCons piece308 (allClosedNil _))
  decide +kernel

theorem piece310 : Closed 999999999999999999999999 ⟨8769751315963157,12816335418163200,59⟩ := by
  apply A362809Fast.closePiece _ 35 _ (by decide +kernel) [⟨8769751315963157,12816335418163200,73⟩] (allClosedCons piece307 (allClosedNil _))
  decide +kernel

theorem piece311 : Closed 999999999999999999999999 ⟨412178311850268379,602634771641548800,59⟩ := by
  apply A362809Fast.closePiece _ 33 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece312 : Closed 999999999999999999999999 ⟨11008836758336729,16020419272704000,61⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece313 : Closed 999999999999999999999999 ⟨186590453531131,267006987878400,59⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨11008836758336729,16020419272704000,61⟩] (allClosedCons piece312 (allClosedNil _))
  decide +kernel

theorem piece314 : Closed 999999999999999999999999 ⟨3520574594927,4944573849600,53⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [⟨186590453531131,267006987878400,59⟩] (allClosedCons piece313 (allClosedNil _))
  decide +kernel

theorem piece315 : Closed 999999999999999999999999 ⟨165467005961569,237339544780800,53⟩ := by
  apply A362809Fast.closePiece _ 31 _ (by decide +kernel) [⟨8769751315963157,12816335418163200,59⟩,⟨165467005961569,237339544780800,59⟩] (allClosedCons piece310 (allClosedCons piece309 (allClosedNil _)))
  decide +kernel

theorem piece316 : Closed 999999999999999999999999 ⟨377099306586415751,551393703331430400,59⟩ := by
  apply A362809Fast.closePiece _ 34 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece317 : Closed 999999999999999999999999 ⟨7115081256347467,10210994506137600,53⟩ := by
  apply A362809Fast.closePiece _ 22 _ (by decide +kernel) [⟨377099306586415751,551393703331430400,59⟩] (allClosedCons piece316 (allClosedNil _))
  decide +kernel

theorem piece318 : Closed 999999999999999999999999 ⟨203947705022399,291280350412800,59⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece319 : Closed 999999999999999999999999 ⟨3848069906083,5394080563200,53⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨203947705022399,291280350412800,59⟩] (allClosedCons piece318 (allClosedNil _))
  decide +kernel

theorem piece320 : Closed 999999999999999999999999 ⟨3520574594927,4944573849600,47⟩ := by
  apply A362809Fast.closePiece _ 23 _ (by decide +kernel) [⟨165467005961569,237339544780800,53⟩,⟨412178311850268379,602634771641548800,59⟩,⟨3520574594927,4944573849600,53⟩] (allClosedCons piece315 (allClosedCons piece311 (allClosedCons piece314 (allClosedNil _))))
  decide +kernel

theorem piece321 : Closed 999999999999999999999999 ⟨81873827789,112376678400,47⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [⟨3848069906083,5394080563200,53⟩] (allClosedCons piece319 (allClosedNil _))
  decide +kernel

theorem piece322 : Closed 999999999999999999999999 ⟨359559803954489437,525774902987980800,59⟩ := by
  apply A362809Fast.closePiece _ 35 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece323 : Closed 999999999999999999999999 ⟨6784147244424329,9736572277555200,53⟩ := by
  apply A362809Fast.closePiece _ 23 _ (by decide +kernel) [⟨359559803954489437,525774902987980800,59⟩] (allClosedCons piece322 (allClosedNil _))
  decide +kernel

theorem piece324 : Closed 999999999999999999999999 ⟨144343558392007,202845255782400,47⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [⟨6784147244424329,9736572277555200,53⟩] (allClosedCons piece323 (allClosedNil _))
  decide +kernel

theorem piece325 : Closed 999999999999999999999999 ⟨213896373560077,305150843289600,59⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece326 : Closed 999999999999999999999999 ⟨85867673047,117727948800,47⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [⟨213896373560077,305150843289600,59⟩] (allClosedCons piece325 (allClosedNil _))
  decide +kernel

theorem piece327 : Closed 999999999999999999999999 ⟨81873827789,112376678400,43⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [⟨3520574594927,4944573849600,47⟩,⟨7115081256347467,10210994506137600,53⟩,⟨81873827789,112376678400,47⟩] (allClosedCons piece320 (allClosedCons piece317 (allClosedCons piece321 (allClosedNil _))))
  decide +kernel

theorem piece328 : Closed 999999999999999999999999 ⟨1996922629,2675635200,43⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨85867673047,117727948800,47⟩] (allClosedCons piece326 (allClosedNil _))
  decide +kernel

theorem piece329 : Closed 999999999999999999999999 ⟨1996922629,2675635200,41⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [⟨81873827789,112376678400,43⟩,⟨144343558392007,202845255782400,47⟩,⟨1996922629,2675635200,43⟩] (allClosedCons piece327 (allClosedCons piece324 (allClosedCons piece328 (allClosedNil _))))
  decide +kernel

theorem piece330 : Closed 999999999999999999999999 ⟨16039875156896614153,23862414506692608000,61⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece331 : Closed 999999999999999999999999 ⟨5129477184808639,7364942748979200,59⟩ := by
  apply A362809Fast.closePiece _ 23 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece332 : Closed 999999999999999999999999 ⟨109137812442737,153436307270400,53⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece333 : Closed 999999999999999999999999 ⟨109137812442737,153436307270400,47⟩ := by
  apply A362809Fast.closePiece _ 31 _ (by decide +kernel) [⟨16039875156896614153,23862414506692608000,61⟩,⟨5129477184808639,7364942748979200,59⟩,⟨109137812442737,153436307270400,53⟩] (allClosedCons piece330 (allClosedCons piece331 (allClosedCons piece332 (allClosedNil _))))
  decide +kernel

theorem piece334 : Closed 999999999999999999999999 ⟨2538088661459,3487188801600,43⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [⟨109137812442737,153436307270400,47⟩] (allClosedCons piece333 (allClosedNil _))
  decide +kernel

theorem piece335 : Closed 999999999999999999999999 ⟨84747399452131,116820824853600,41⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece336 : Closed 999999999999999999999999 ⟨155473116788873,217406731449600,47⟩ := by
  apply A362809Fast.closePiece _ 23 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece337 : Closed 999999999999999999999999 ⟨5337645353599,7416860774400,53⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece338 : Closed 999999999999999999999999 ⟨64416859,83613600,41⟩ := by
  apply A362809Fast.closePiece _ 15 _ (by decide +kernel) [⟨5337645353599,7416860774400,53⟩] (allClosedCons piece337 (allClosedNil _))
  decide +kernel

theorem piece339 : Closed 999999999999999999999999 ⟨61904601499,83028304800,37⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [⟨84747399452131,116820824853600,41⟩,⟨2538088661459,3487188801600,43⟩] (allClosedCons piece335 (allClosedCons piece334 (allClosedNil _)))
  decide +kernel

theorem piece340 : Closed 999999999999999999999999 ⟨64416859,83613600,37⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [⟨155473116788873,217406731449600,47⟩,⟨64416859,83613600,41⟩] (allClosedCons piece336 (allClosedCons piece338 (allClosedNil _)))
  decide +kernel

theorem piece341 : Closed 999999999999999999999999 ⟨68859401,89187840,41⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece342 : Closed 999999999999999999999999 ⟨2221271,2787120,31⟩ := by
  apply A362809Fast.closePiece _ 23 _ (by decide +kernel) [⟨68859401,89187840,41⟩] (allClosedCons piece341 (allClosedNil _))
  decide +kernel

theorem piece343 : Closed 999999999999999999999999 ⟨64416859,83613600,31⟩ := by
  apply A362809Fast.closePiece _ 23 _ (by decide +kernel) [⟨112085270243141,158113986508800,43⟩,⟨2733787079101,3764618726400,43⟩,⟨1996922629,2675635200,41⟩,⟨61904601499,83028304800,37⟩,⟨64416859,83613600,37⟩] (allClosedCons piece305 (allClosedCons piece306 (allClosedCons piece329 (allClosedCons piece339 (allClosedCons piece340 (allClosedNil _))))))
  decide +kernel

theorem piece344 : Closed 999999999999999999999999 ⟨80973215683321,113734139904000,47⟩ := by
  apply A362809Fast.closePiece _ 23 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece345 : Closed 999999999999999999999999 ⟨62877102819323,86593038336000,41⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece346 : Closed 999999999999999999999999 ⟨45929220467,61544448000,37⟩ := by
  apply A362809Fast.closePiece _ 15 _ (by decide +kernel) [⟨62877102819323,86593038336000,41⟩,⟨80973215683321,113734139904000,47⟩] (allClosedCons piece345 (allClosedCons piece344 (allClosedNil _)))
  decide +kernel

theorem piece347 : Closed 999999999999999999999999 ⟨1056372070741,1415527142400,37⟩ := by
  apply A362809Fast.closePiece _ 15 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece348 : Closed 999999999999999999999999 ⟨5167839469,6807628800,41⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece349 : Closed 999999999999999999999999 ⟨51089233,64108800,29⟩ := by
  apply A362809Fast.closePiece _ 15 _ (by decide +kernel) [⟨45929220467,61544448000,37⟩] (allClosedCons piece346 (allClosedNil _))
  decide +kernel

end A362809QCert24
