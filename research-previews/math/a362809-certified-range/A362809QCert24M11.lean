import A362809QCert24M10

namespace A362809QCert24
open A362809FactorSearch

set_option maxHeartbeats 18000000
set_option maxRecDepth 64000

theorem piece770 : Closed 999999999999999999999999 ⟨7440180757756047067,11080465256860876800,101⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece771 : Closed 999999999999999999999999 ⟨94179503262734773,138505815710760960,73⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨6875103738179638429,10249430362596311040,149⟩,⟨7440180757756047067,11080465256860876800,101⟩] (allClosedCons piece769 (allClosedCons piece770 (allClosedNil _)))
  decide +kernel

theorem piece772 : Closed 999999999999999999999999 ⟨5556590692501351607,8310348942645657600,61⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨5556590692501351607,8310348942645657600,241⟩] (allClosedCons piece767 (allClosedNil _))
  decide +kernel

theorem piece773 : Closed 999999999999999999999999 ⟨7443734701275395549,11080465256860876800,79⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece774 : Closed 999999999999999999999999 ⟨104841333820780219,153895350789734400,71⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨7443734701275395549,11080465256860876800,79⟩] (allClosedCons piece773 (allClosedNil _))
  decide +kernel

theorem piece775 : Closed 999999999999999999999999 ⟨1776971759674241,2564922513162240,73⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece776 : Closed 999999999999999999999999 ⟨2003819218356059,2885537827307520,61⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece777 : Closed 999999999999999999999999 ⟨2003819218356059,2885537827307520,59⟩ := by
  apply A362809Fast.closePiece _ 33 _ (by decide +kernel) [⟨2003819218356059,2885537827307520,61⟩] (allClosedCons piece776 (allClosedNil _))
  decide +kernel

theorem piece778 : Closed 999999999999999999999999 ⟨1776971759674241,2564922513162240,53⟩ := by
  apply A362809Fast.closePiece _ 30 _ (by decide +kernel) [⟨5556590692501351607,8310348942645657600,61⟩,⟨6686744731654168883,9972418731174789120,163⟩,⟨94179503262734773,138505815710760960,73⟩,⟨104841333820780219,153895350789734400,71⟩,⟨1776971759674241,2564922513162240,73⟩] (allClosedCons piece772 (allClosedCons piece768 (allClosedCons piece771 (allClosedCons piece774 (allClosedCons piece775 (allClosedNil _))))))
  decide +kernel

theorem piece779 : Closed 999999999999999999999999 ⟨2190221006110111,3147859447971840,61⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece780 : Closed 999999999999999999999999 ⟨41324924643587,58293693480960,53⟩ := by
  apply A362809Fast.closePiece _ 26 _ (by decide +kernel) [⟨2190221006110111,3147859447971840,61⟩] (allClosedCons piece779 (allClosedNil _))
  decide +kernel

theorem piece781 : Closed 999999999999999999999999 ⟨37807909780303,53435885690880,47⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [⟨1776971759674241,2564922513162240,53⟩,⟨2003819218356059,2885537827307520,59⟩] (allClosedCons piece778 (allClosedCons piece777 (allClosedNil _)))
  decide +kernel

theorem piece782 : Closed 999999999999999999999999 ⟨2297061055188653,3297757516922880,59⟩ := by
  apply A362809Fast.closePiece _ 22 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece783 : Closed 999999999999999999999999 ⟨21445212581,28915522560,43⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [⟨2297061055188653,3297757516922880,59⟩] (allClosedCons piece782 (allClosedNil _))
  decide +kernel

theorem piece784 : Closed 999999999999999999999999 ⟨879253715821,1214451947520,43⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [⟨37807909780303,53435885690880,47⟩,⟨41324924643587,58293693480960,53⟩] (allClosedCons piece781 (allClosedCons piece780 (allClosedNil _)))
  decide +kernel

theorem piece785 : Closed 999999999999999999999999 ⟨21445212581,28915522560,41⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨879253715821,1214451947520,43⟩,⟨21445212581,28915522560,43⟩] (allClosedCons piece784 (allClosedCons piece783 (allClosedNil _)))
  decide +kernel

theorem piece786 : Closed 999999999999999999999999 ⟨37314648445727419,53024148529047360,43⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece787 : Closed 999999999999999999999999 ⟨27256865190451,37685961996480,43⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece788 : Closed 999999999999999999999999 ⟨664801590011,897284809440,41⟩ := by
  apply A362809Fast.closePiece _ 14 _ (by decide +kernel) [⟨27256865190451,37685961996480,43⟩] (allClosedCons piece787 (allClosedNil _))
  decide +kernel

theorem piece789 : Closed 999999999999999999999999 ⟨691781051,903610080,37⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece790 : Closed 999999999999999999999999 ⟨664801590011,897284809440,37⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨37314648445727419,53024148529047360,43⟩,⟨664801590011,897284809440,41⟩] (allClosedCons piece786 (allClosedCons piece788 (allClosedNil _)))
  decide +kernel

theorem piece791 : Closed 999999999999999999999999 ⟨23854519,30120336,31⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece792 : Closed 999999999999999999999999 ⟨581787863891,760839687360,31⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece793 : Closed 999999999999999999999999 ⟨27685061750055827,39372076719118080,43⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece794 : Closed 999999999999999999999999 ⟨869581924946969,1231251866127360,47⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece795 : Closed 999999999999999999999999 ⟨20222835463883,27982996957440,43⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [⟨869581924946969,1231251866127360,47⟩] (allClosedCons piece794 (allClosedNil _))
  decide +kernel

theorem piece796 : Closed 999999999999999999999999 ⟨493239889363,666261832320,41⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [⟨20222835463883,27982996957440,43⟩] (allClosedCons piece795 (allClosedNil _))
  decide +kernel

theorem piece797 : Closed 999999999999999999999999 ⟨15290436570253,20674937484180,37⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece798 : Closed 999999999999999999999999 ⟨493239889363,666261832320,37⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [⟨27685061750055827,39372076719118080,43⟩,⟨493239889363,666261832320,41⟩] (allClosedCons piece793 (allClosedCons piece796 (allClosedNil _)))
  decide +kernel

theorem piece799 : Closed 999999999999999999999999 ⟨548653937,694022742,29⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨493239889363,666261832320,37⟩,⟨15290436570253,20674937484180,37⟩] (allClosedCons piece798 (allClosedCons piece797 (allClosedNil _)))
  decide +kernel

theorem piece800 : Closed 999999999999999999999999 ⟨12619040551,15963778080,29⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece801 : Closed 999999999999999999999999 ⟨22870268402220031,32470428778905600,43⟩ := by
  apply A362809Fast.closePiece _ 24 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece802 : Closed 999999999999999999999999 ⟨718350285825757,1015422079795200,47⟩ := by
  apply A362809Fast.closePiece _ 15 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece803 : Closed 999999999999999999999999 ⟨16705820600599,23077774540800,43⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨718350285825757,1015422079795200,47⟩] (allClosedCons piece802 (allClosedNil _))
  decide +kernel

theorem piece804 : Closed 999999999999999999999999 ⟨407459039039,549470822400,41⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [⟨16705820600599,23077774540800,43⟩] (allClosedCons piece803 (allClosedNil _))
  decide +kernel

theorem piece805 : Closed 999999999999999999999999 ⟨407459039039,549470822400,37⟩ := by
  apply A362809Fast.closePiece _ 22 _ (by decide +kernel) [⟨22870268402220031,32470428778905600,43⟩,⟨407459039039,549470822400,41⟩] (allClosedCons piece801 (allClosedCons piece804 (allClosedNil _)))
  decide +kernel

theorem piece806 : Closed 999999999999999999999999 ⟨13143839969,17170963200,31⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [⟨407459039039,549470822400,37⟩] (allClosedCons piece805 (allClosedNil _))
  decide +kernel

theorem piece807 : Closed 999999999999999999999999 ⟨10424424803,13188253680,29⟩ := by
  apply A362809Fast.closePiece _ 23 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece808 : Closed 999999999999999999999999 ⟨59405021,75893760,37⟩ := by
  apply A362809Fast.closePiece _ 22 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece809 : Closed 999999999999999999999999 ⟨1037153,1255014,23⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [⟨1203698336958949,1708733890160640,43⟩,⟨29358496023389,40684140241920,43⟩,⟨21445212581,28915522560,41⟩,⟨664801590011,897284809440,37⟩,⟨691781051,903610080,37⟩,⟨581787863891,760839687360,31⟩,⟨23854519,30120336,31⟩,⟨548653937,694022742,29⟩,⟨12619040551,15963778080,29⟩] (allClosedCons piece766 (allClosedCons piece765 (allClosedCons piece785 (allClosedCons piece790 (allClosedCons piece789 (allClosedCons piece792 (allClosedCons piece791 (allClosedCons piece799 (allClosedCons piece800 (allClosedNil _))))))))))
  decide +kernel

theorem piece810 : Closed 999999999999999999999999 ⟨374412233,453125934,23⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece811 : Closed 999999999999999999999999 ⟨54587,65880,23⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [⟨1255501,1581120,29⟩,⟨25959994177,34974374400,37⟩,⟨1101716192877703,1527015067729200,41⟩,⟨32995152598967,45582539335200,43⟩,⟨837419167,1092949200,37⟩,⟨704269519447,920263226400,31⟩,⟨28876523,36431640,31⟩,⟨664160029,837993600,29⟩,⟨15275680667,19273918680,29⟩,⟨54587,65880,29⟩] (allClosedCons piece760 (allClosedCons piece754 (allClosedCons piece753 (allClosedCons piece752 (allClosedCons piece755 (allClosedCons piece756 (allClosedCons piece757 (allClosedCons piece762 (allClosedCons piece763 (allClosedCons piece761 (allClosedNil _)))))))))))
  decide +kernel

theorem piece812 : Closed 999999999999999999999999 ⟨19705907,23848560,23⟩ := by
  apply A362809Fast.closePiece _ 16 _ (by decide +kernel) [⟨13143839969,17170963200,31⟩,⟨10424424803,13188253680,29⟩] (allClosedCons piece806 (allClosedCons piece807 (allClosedNil _)))
  decide +kernel

theorem piece813 : Closed 999999999999999999999999 ⟨46310709700894301,67312853275852800,47⟩ := by
  apply A362809Fast.closePiece _ 33 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece814 : Closed 999999999999999999999999 ⟨26268128020927,36424704153600,43⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece815 : Closed 999999999999999999999999 ⟨1076993248858007,1529837574451200,43⟩ := by
  apply A362809Fast.closePiece _ 22 _ (by decide +kernel) [⟨46310709700894301,67312853275852800,47⟩] (allClosedCons piece813 (allClosedNil _))
  decide +kernel

theorem piece816 : Closed 999999999999999999999999 ⟨4971686409080156701,7440294912196608000,271⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece817 : Closed 999999999999999999999999 ⟨4971686409080156701,7440294912196608000,89⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [⟨4971686409080156701,7440294912196608000,271⟩] (allClosedCons piece816 (allClosedNil _))
  decide +kernel

theorem piece818 : Closed 999999999999999999999999 ⟨5982876865164256369,8928353894635929600,221⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece819 : Closed 999999999999999999999999 ⟨6151408607844939647,9176363725042483200,179⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece820 : Closed 999999999999999999999999 ⟨6657003835886989481,9920393216262144000,127⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece821 : Closed 999999999999999999999999 ⟨6994067321248356037,10416412877075251200,101⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece822 : Closed 999999999999999999999999 ⟨84265871340341639,124004915203276800,73⟩ := by
  apply A362809Fast.closePiece _ 39 _ (by decide +kernel) [⟨6151408607844939647,9176363725042483200,179⟩,⟨6657003835886989481,9920393216262144000,127⟩,⟨6994067321248356037,10416412877075251200,101⟩] (allClosedCons piece819 (allClosedCons piece820 (allClosedCons piece821 (allClosedNil _))))
  decide +kernel

theorem piece823 : Closed 999999999999999999999999 ⟨6660183680088511807,9920393216262144000,103⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece824 : Closed 999999999999999999999999 ⟨6847794487978329041,10195959694491648000,89⟩ := by
  apply A362809Fast.closePiece _ 40 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece825 : Closed 999999999999999999999999 ⟨1589922100761163,2296387318579200,73⟩ := by
  apply A362809Fast.closePiece _ 23 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece826 : Closed 999999999999999999999999 ⟨93805403944908617,137783239114752000,61⟩ := by
  apply A362809Fast.closePiece _ 39 _ (by decide +kernel) [⟨6660183680088511807,9920393216262144000,103⟩,⟨6847794487978329041,10195959694491648000,89⟩] (allClosedCons piece823 (allClosedCons piece824 (allClosedNil _)))
  decide +kernel

theorem piece827 : Closed 999999999999999999999999 ⟨1792890879581737,2583435733401600,61⟩ := by
  apply A362809Fast.closePiece _ 22 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece828 : Closed 999999999999999999999999 ⟨1792890879581737,2583435733401600,59⟩ := by
  apply A362809Fast.closePiece _ 34 _ (by decide +kernel) [⟨1792890879581737,2583435733401600,61⟩] (allClosedCons piece827 (allClosedNil _))
  decide +kernel

theorem piece829 : Closed 999999999999999999999999 ⟨1589922100761163,2296387318579200,53⟩ := by
  apply A362809Fast.closePiece _ 36 _ (by decide +kernel) [⟨4971686409080156701,7440294912196608000,89⟩,⟨5982876865164256369,8928353894635929600,221⟩,⟨84265871340341639,124004915203276800,73⟩,⟨93805403944908617,137783239114752000,61⟩,⟨1589922100761163,2296387318579200,73⟩] (allClosedCons piece817 (allClosedCons piece818 (allClosedCons piece822 (allClosedCons piece826 (allClosedCons piece825 (allClosedNil _))))))
  decide +kernel

theorem piece830 : Closed 999999999999999999999999 ⟨33828129803429,47841402470400,53⟩ := by
  apply A362809Fast.closePiece _ 21 _ (by decide +kernel) [⟨1792890879581737,2583435733401600,59⟩] (allClosedCons piece828 (allClosedNil _))
  decide +kernel

theorem piece831 : Closed 999999999999999999999999 ⟨1959671426519573,2818293527347200,61⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece832 : Closed 999999999999999999999999 ⟨1959671426519573,2818293527347200,59⟩ := by
  apply A362809Fast.closePiece _ 28 _ (by decide +kernel) [⟨1959671426519573,2818293527347200,61⟩] (allClosedCons piece831 (allClosedNil _))
  decide +kernel

theorem piece833 : Closed 999999999999999999999999 ⟨786700693103,1087304601600,47⟩ := by
  apply A362809Fast.closePiece _ 19 _ (by decide +kernel) [⟨1959671426519573,2818293527347200,59⟩] (allClosedCons piece832 (allClosedNil _))
  decide +kernel

theorem piece834 : Closed 999999999999999999999999 ⟨2055265154642479,2952497981030400,59⟩ := by
  apply A362809Fast.closePiece _ 24 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece835 : Closed 999999999999999999999999 ⟨825076336669,1139081011200,47⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [⟨2055265154642479,2952497981030400,59⟩] (allClosedCons piece834 (allClosedNil _))
  decide +kernel

theorem piece836 : Closed 999999999999999999999999 ⟨786700693103,1087304601600,43⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [⟨1589922100761163,2296387318579200,53⟩,⟨33828129803429,47841402470400,53⟩,⟨786700693103,1087304601600,47⟩] (allClosedCons piece829 (allClosedCons piece830 (allClosedCons piece833 (allClosedNil _))))
  decide +kernel

theorem piece837 : Closed 999999999999999999999999 ⟨32254728417223,44605376870400,43⟩ := by
  apply A362809Fast.closePiece _ 18 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece838 : Closed 999999999999999999999999 ⟨33386790714598217,47472772232188800,43⟩ := by
  apply A362809Fast.closePiece _ 20 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

theorem piece839 : Closed 999999999999999999999999 ⟨1048672023906299,1484578520409600,47⟩ := by
  apply A362809Fast.closePiece _ 17 _ (by decide +kernel) [] (allClosedNil _)
  decide +kernel

end A362809QCert24
