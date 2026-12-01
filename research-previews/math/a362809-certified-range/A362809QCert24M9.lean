import A362809QCert24M8

namespace A362809QCert24
open A362809FactorSearch

set_option maxHeartbeats 18000000
set_option maxRecDepth 64000

theorem piece630 : Closed 999999999999999999999999 ⟨9765048341507510077,14613999452946432000,149⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece631 : Closed 999999999999999999999999 ⟨11751159868593783313,17536799343535718400,109⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece632 : Closed 999999999999999999999999 ⟨13075234219984632137,19485332603928576000,97⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece633 : Closed 999999999999999999999999 ⟨165509293923856103,243566657549107200,83⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece634 : Closed 999999999999999999999999 ⟨13081479853717607839,19485332603928576000,97⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece635 : Closed 999999999999999999999999 ⟨3122816866487851,4510493658316800,61⟩ := by
  apply A362809Fast.closePiece _ 27 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece636 : Closed 999999999999999999999999 ⟨3122816866487851,4510493658316800,59⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨13081479853717607839,19485332603928576000,97⟩,⟨3122816866487851,4510493658316800,61⟩] (allClosedCons piece634 (allClosedCons piece635 (allClosedNil _)))
  decide +kernel

theorem piece637 : Closed 999999999999999999999999 ⟨207766985989521491,304458321936384000,61⟩ := by
  apply A362809Fast.closePiece _ 33 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece638 : Closed 999999999999999999999999 ⟨3521474338805449,5074305365606400,59⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [⟨207766985989521491,304458321936384000,61⟩] (allClosedCons piece637 (allClosedNil _))
  decide +kernel

theorem piece639 : Closed 999999999999999999999999 ⟨3849053347066421,5535605853388800,59⟩ := by
  apply A362809Fast.closePiece _ 28 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece640 : Closed 999999999999999999999999 ⟨66442912052933,93968617881600,47⟩ := by
  apply A362809Fast.closePiece _ 23 _ (by decide +kernel) [⟨9765048341507510077,14613999452946432000,149⟩,⟨11751159868593783313,17536799343535718400,109⟩,⟨13075234219984632137,19485332603928576000,97⟩,⟨165509293923856103,243566657549107200,83⟩,⟨3122816866487851,4510493658316800,59⟩,⟨3521474338805449,5074305365606400,59⟩] (allClosedCons piece630 (allClosedCons piece631 (allClosedCons piece632 (allClosedCons piece633 (allClosedCons piece636 (allClosedCons piece638 (allClosedNil _)))))))
  decide +kernel

theorem piece641 : Closed 999999999999999999999999 ⟨1545184001231,2135650406400,43⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [⟨66442912052933,93968617881600,47⟩,⟨3849053347066421,5535605853388800,59⟩] (allClosedCons piece640 (allClosedCons piece639 (allClosedNil _)))
  decide +kernel

theorem piece642 : Closed 999999999999999999999999 ⟨2597454306069311,3679725650227200,43⟩ := by
  apply A362809Fast.closePiece _ 25 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece643 : Closed 999999999999999999999999 ⟨292452141710597453,436238789640192000,173⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece644 : Closed 999999999999999999999999 ⟨4956815961196567,7270646494003200,89⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece645 : Closed 999999999999999999999999 ⟨4956815961196567,7270646494003200,73⟩ := by
  apply A362809Fast.closePiece _ 34 _ (by decide +kernel) [⟨4956815961196567,7270646494003200,89⟩] (allClosedCons piece644 (allClosedNil _))
  decide +kernel

theorem piece646 : Closed 999999999999999999999999 ⟨17254676360925249727,25745359235265331200,61⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece647 : Closed 999999999999999999999999 ⟨15499963510661665009,23128734347034624000,73⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece648 : Closed 999999999999999999999999 ⟨5517964937935801,8078496104448000,83⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece649 : Closed 999999999999999999999999 ⟨5517964937935801,8078496104448000,73⟩ := by
  apply A362809Fast.closePiece _ 26 _ (by decide +kernel) [⟨5517964937935801,8078496104448000,83⟩] (allClosedCons piece648 (allClosedNil _))
  decide +kernel

theorem piece650 : Closed 999999999999999999999999 ⟨6640262891414269,9694195325337600,79⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece651 : Closed 999999999999999999999999 ⟨6827312550327347,9963478528819200,79⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece652 : Closed 999999999999999999999999 ⟨93524829456539,134641601740800,73⟩ := by
  apply A362809Fast.closePiece _ 15 _ (by decide +kernel) [⟨6827312550327347,9963478528819200,79⟩] (allClosedCons piece651 (allClosedNil _))
  decide +kernel

theorem piece653 : Closed 999999999999999999999999 ⟨93524829456539,134641601740800,61⟩ := by
  apply A362809Fast.closePiece _ 23 _ (by decide +kernel) [⟨6640262891414269,9694195325337600,79⟩,⟨93524829456539,134641601740800,73⟩] (allClosedCons piece650 (allClosedCons piece652 (allClosedNil _)))
  decide +kernel

theorem piece654 : Closed 999999999999999999999999 ⟨325559931338212259,476765911764172800,61⟩ := by
  apply A362809Fast.closePiece _ 32 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece655 : Closed 999999999999999999999999 ⟨4956815961196567,7270646494003200,59⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨292452141710597453,436238789640192000,173⟩,⟨17254676360925249727,25745359235265331200,61⟩,⟨4956815961196567,7270646494003200,73⟩] (allClosedCons piece643 (allClosedCons piece646 (allClosedCons piece645 (allClosedNil _))))
  decide +kernel

theorem piece656 : Closed 999999999999999999999999 ⟨262711245943418051,385478905783910400,59⟩ := by
  apply A362809Fast.closePiece _ 39 _ (by decide +kernel) [⟨15499963510661665009,23128734347034624000,73⟩] (allClosedCons piece647 (allClosedNil _))
  decide +kernel

theorem piece657 : Closed 999999999999999999999999 ⟨13745250660398080291,20512311421206528000,83⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece658 : Closed 999999999999999999999999 ⟨232970350176238649,341871857020108800,67⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece659 : Closed 999999999999999999999999 ⟨4395666984457333,6330960315187200,61⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece660 : Closed 999999999999999999999999 ⟨6222385993842499,9088308117504000,79⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece661 : Closed 999999999999999999999999 ⟨6222385993842499,9088308117504000,73⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [⟨6222385993842499,9088308117504000,79⟩] (allClosedCons piece660 (allClosedNil _))
  decide +kernel

theorem piece662 : Closed 999999999999999999999999 ⟨105464169387161,151471801958400,73⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece663 : Closed 999999999999999999999999 ⟨7487956026488431,10905969741004800,73⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece664 : Closed 999999999999999999999999 ⟨6222385993842499,9088308117504000,61⟩ := by
  apply A362809Fast.closePiece _ 26 _ (by decide +kernel) [⟨6222385993842499,9088308117504000,73⟩] (allClosedCons piece661 (allClosedNil _))
  decide +kernel

theorem piece665 : Closed 999999999999999999999999 ⟨8335649161562593,12117744156672000,73⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece666 : Closed 999999999999999999999999 ⟨117403509317783,168302002176000,61⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [⟨8335649161562593,12117744156672000,73⟩] (allClosedCons piece665 (allClosedNil _))
  decide +kernel

theorem piece667 : Closed 999999999999999999999999 ⟨5589600977519533,8030810537164800,59⟩ := by
  apply A362809Fast.closePiece _ 24 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece668 : Closed 999999999999999999999999 ⟨1989889988437,2805033369600,59⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨117403509317783,168302002176000,61⟩] (allClosedCons piece666 (allClosedNil _))
  decide +kernel

theorem piece669 : Closed 999999999999999999999999 ⟨4395666984457333,6330960315187200,53⟩ := by
  apply A362809Fast.closePiece _ 34 _ (by decide +kernel) [⟨13745250660398080291,20512311421206528000,83⟩,⟨232970350176238649,341871857020108800,67⟩,⟨4395666984457333,6330960315187200,61⟩] (allClosedCons piece657 (allClosedCons piece658 (allClosedCons piece659 (allClosedNil _))))
  decide +kernel

theorem piece670 : Closed 999999999999999999999999 ⟨1989889988437,2805033369600,53⟩ := by
  apply A362809Fast.closePiece _ 25 _ (by decide +kernel) [⟨6222385993842499,9088308117504000,61⟩,⟨7487956026488431,10905969741004800,73⟩,⟨105464169387161,151471801958400,73⟩,⟨5589600977519533,8030810537164800,59⟩,⟨1989889988437,2805033369600,59⟩] (allClosedCons piece664 (allClosedCons piece663 (allClosedCons piece662 (allClosedCons piece667 (allClosedCons piece668 (allClosedNil _))))))
  decide +kernel

theorem piece671 : Closed 999999999999999999999999 ⟨12575442093555690479,18768182472474624000,101⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece672 : Closed 999999999999999999999999 ⟨15133159129533119051,22521818966969548800,73⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece673 : Closed 999999999999999999999999 ⟨213143086331452381,312803041207910400,61⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨15133159129533119051,22521818966969548800,73⟩] (allClosedCons piece672 (allClosedNil _))
  decide +kernel

theorem piece674 : Closed 999999999999999999999999 ⟨4021567666631177,5792648911257600,61⟩ := by
  apply A362809Fast.closePiece _ 22 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece675 : Closed 999999999999999999999999 ⟨4534959283647923,6516730025164800,59⟩ := by
  apply A362809Fast.closePiece _ 25 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece676 : Closed 999999999999999999999999 ⟨4021567666631177,5792648911257600,53⟩ := by
  apply A362809Fast.closePiece _ 35 _ (by decide +kernel) [⟨12575442093555690479,18768182472474624000,101⟩,⟨213143086331452381,312803041207910400,61⟩,⟨4021567666631177,5792648911257600,61⟩] (allClosedCons piece671 (allClosedCons piece673 (allClosedCons piece674 (allClosedNil _))))
  decide +kernel

theorem piece677 : Closed 999999999999999999999999 ⟨6801212597920871,9914517946368000,79⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece678 : Closed 999999999999999999999999 ⟨482886094452381841,713845292138496000,73⟩ := by
  apply A362809Fast.closePiece _ 22 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece679 : Closed 999999999999999999999999 ⟨8184510075464099,11897421535641600,73⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece680 : Closed 999999999999999999999999 ⟨115274789795269,165241965772800,61⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [⟨8184510075464099,11897421535641600,73⟩] (allClosedCons piece679 (allClosedNil _))
  decide +kernel

theorem piece681 : Closed 999999999999999999999999 ⟨9111058385893997,13219357261824000,73⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece682 : Closed 999999999999999999999999 ⟨128324765998507,183602184192000,61⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [⟨9111058385893997,13219357261824000,73⟩] (allClosedCons piece681 (allClosedNil _))
  decide +kernel

theorem piece683 : Closed 999999999999999999999999 ⟨115274789795269,165241965772800,59⟩ := by
  apply A362809Fast.closePiece _ 24 _ (by decide +kernel) [⟨482886094452381841,713845292138496000,73⟩,⟨6801212597920871,9914517946368000,79⟩,⟨115274789795269,165241965772800,61⟩] (allClosedCons piece678 (allClosedCons piece677 (allClosedCons piece680 (allClosedNil _))))
  decide +kernel

theorem piece684 : Closed 999999999999999999999999 ⟨6109563859149257,8760884222361600,59⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece685 : Closed 999999999999999999999999 ⟨144706651019593,206552457216000,61⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece686 : Closed 999999999999999999999999 ⟨102224813592031,143885461708800,53⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece687 : Closed 999999999999999999999999 ⟨46276511359,63750758400,53⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [⟨144706651019593,206552457216000,61⟩] (allClosedCons piece685 (allClosedNil _))
  decide +kernel

theorem piece688 : Closed 999999999999999999999999 ⟨1989889988437,2805033369600,47⟩ := by
  apply A362809Fast.closePiece _ 34 _ (by decide +kernel) [⟨4956815961196567,7270646494003200,59⟩,⟨262711245943418051,385478905783910400,59⟩,⟨5517964937935801,8078496104448000,73⟩,⟨325559931338212259,476765911764172800,61⟩,⟨93524829456539,134641601740800,61⟩,⟨4395666984457333,6330960315187200,53⟩,⟨1989889988437,2805033369600,53⟩] (allClosedCons piece655 (allClosedCons piece656 (allClosedCons piece649 (allClosedCons piece654 (allClosedCons piece653 (allClosedCons piece669 (allClosedCons piece670 (allClosedNil _))))))))
  decide +kernel

theorem piece689 : Closed 999999999999999999999999 ⟨85565269502791,120680185651200,47⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [⟨4021567666631177,5792648911257600,53⟩,⟨4534959283647923,6516730025164800,59⟩] (allClosedCons piece676 (allClosedCons piece675 (allClosedNil _)))
  decide +kernel

theorem piece690 : Closed 999999999999999999999999 ⟨11990537810134495573,17896177013096448000,107⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece691 : Closed 999999999999999999999999 ⟨14429291263043206537,21475412415715737600,73⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece692 : Closed 999999999999999999999999 ⟨203229454409059247,298269616884940800,67⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨14429291263043206537,21475412415715737600,73⟩] (allClosedCons piece691 (allClosedNil _))
  decide +kernel

theorem piece693 : Closed 999999999999999999999999 ⟨3834518007718099,5523511423795200,61⟩ := by
  apply A362809Fast.closePiece _ 22 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece694 : Closed 999999999999999999999999 ⟨4324030944873601,6213950351769600,59⟩ := by
  apply A362809Fast.closePiece _ 25 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece695 : Closed 999999999999999999999999 ⟨3834518007718099,5523511423795200,53⟩ := by
  apply A362809Fast.closePiece _ 35 _ (by decide +kernel) [⟨11990537810134495573,17896177013096448000,107⟩,⟨203229454409059247,298269616884940800,67⟩,⟨3834518007718099,5523511423795200,61⟩] (allClosedCons piece690 (allClosedCons piece692 (allClosedCons piece693 (allClosedNil _))))
  decide +kernel

theorem piece696 : Closed 999999999999999999999999 ⟨89174837388793,125534350540800,53⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece697 : Closed 999999999999999999999999 ⟨7132979066112133,10386637848576000,73⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece698 : Closed 999999999999999999999999 ⟨8583754469389177,12463965418291200,73⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece699 : Closed 999999999999999999999999 ⟨120897950273087,173110630809600,61⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨8583754469389177,12463965418291200,73⟩] (allClosedCons piece698 (allClosedNil _))
  decide +kernel

end A362809QCert24
