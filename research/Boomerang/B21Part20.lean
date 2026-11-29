import research.Boomerang.B21Part19

namespace A256174Search
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem cert21_760 : verify mark21 true (-1) 462 ⟨4424490327271734720,4492559409229761408⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_756 cert21_759
theorem cert21_761 : verify mark21 true (-1) 462 ⟨952764029271810880363008,946456475861252295346176⟩ 10=true :=
  by decide +kernel
theorem cert21_762 : verify mark21 true (-1) 462 ⟨944389781843151819909888,954812636362419651565056⟩ 9=true :=
  by decide +kernel
theorem cert21_763 : verify mark21 true (-1) 462 ⟨2066694018100475436288,2048607090608771202048⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_761 cert21_762
theorem cert21_764 : verify mark21 true (-1) 462 ⟨2044124129066385244032,2071128232582312603392⟩ 10=true :=
  by decide +kernel
theorem cert21_765 : verify mark21 true (-1) 462 ⟨4482961542385958016,4434214481837167104⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_763 cert21_764
theorem cert21_766 : verify mark21 true (-1) 462 ⟨9597866843803392,9724154565432384⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_760 cert21_765
theorem cert21_767 : verify mark21 true (-1) 462 ⟨950697451943565190115328,948532038308316445116672⟩ 10=true :=
  by decide +kernel
theorem cert21_768 : verify mark21 true (-1) 462 ⟨946469807677161503144640,952750551593583191078784⟩ 9=true :=
  by decide +kernel
theorem cert21_769 : verify mark21 true (-1) 462 ⟨2062230631154941972032,2053099650018000963456⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_767 cert21_768
theorem cert21_770 : verify mark21 true (-1) 462 ⟨2048626328438366018496,2066674569791344571520⟩ 10=true :=
  by decide +kernel
theorem cert21_771 : verify mark21 true (-1) 462 ⟨4473321579634944960,4443938636402599488⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_769 cert21_770
theorem cert21_772 : verify mark21 true (-1) 462 ⟨2044133769029136257088,2071118508427747171008⟩ 10=true :=
  by decide +kernel
theorem cert21_773 : verify mark21 true (-1) 462 ⟨2066684273125748104752,2048616709523568610272⟩ 9=true :=
  by decide +kernel
theorem cert21_774 : verify mark21 true (-1) 462 ⟨4434235301999066256,4482940494432353184⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_772 cert21_773
theorem cert21_775 : verify mark21 true (-1) 462 ⟨9703334403533232,9618914797408224⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_771 cert21_774
theorem cert21_776 : verify mark21 true (-1) 462 ⟨20820161899152,21047953604832⟩ 15=true :=
  join (by decide +kernel) rfl rfl cert21_766 cert21_775
theorem cert21_777 : verify mark21 true (-1) 462 ⟨948621889496501040344832,950607600755380594887168⟩ 10=true :=
  by decide +kernel
theorem cert21_778 : verify mark21 true (-1) 462 ⟨948549852959480317244160,950679481705928271069696⟩ 9=true :=
  by decide +kernel
theorem cert21_779 : verify mark21 true (-1) 462 ⟨2057747795900277643008,2057592209427230724864⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_777 cert21_778
theorem cert21_780 : verify mark21 true (-1) 462 ⟨2053128569906254002624,2062201458691245674880⟩ 10=true :=
  by decide +kernel
theorem cert21_781 : verify mark21 true (-1) 462 ⟨4463639520976722240,4453662790968031872⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_779 cert21_780
theorem cert21_782 : verify mark21 true (-1) 462 ⟨2048645650459775254272,2066655121482213706752⟩ 10=true :=
  by decide +kernel
theorem cert21_783 : verify mark21 true (-1) 462 ⟨2062211141114370626688,2053118929943502989568⟩ 9=true :=
  by decide +kernel
theorem cert21_784 : verify mark21 true (-1) 462 ⟨4443980367843080064,4473279483727735296⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_782 cert21_783
theorem cert21_785 : verify mark21 true (-1) 462 ⟨9682423124951808,9639962751013056⟩ 13=true :=
  join (by decide +kernel) rfl rfl cert21_781 cert21_784
theorem cert21_786 : verify mark21 true (-1) 462 ⟨2044143451087794479808,2071108784273181738624⟩ 10=true :=
  by decide +kernel
theorem cert21_787 : verify mark21 true (-1) 462 ⟨2066674528059904090944,2048626370534273228160⟩ 9=true :=
  by decide +kernel
theorem cert21_788 : verify mark21 true (-1) 462 ⟨4434256213277647680,4482919446478748352⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_786 cert21_787
theorem cert21_789 : verify mark21 true (-1) 462 ⟨4473300486517443504,4443959502122839776⟩ 10=true :=
  by decide +kernel
theorem cert21_790 : verify mark21 true (-1) 462 ⟨9618959961304848,9703288845192096⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_788 cert21_789
theorem cert21_791 : verify mark21 true (-1) 462 ⟨21002789708208,20865720240288⟩ 14=true :=
  join (by decide +kernel) rfl rfl cert21_785 cert21_790
theorem cert21_792 : verify mark21 true (-1) 462 ⟨45163896624,45558341136⟩ 16=true :=
  join (by decide +kernel) rfl rfl cert21_776 cert21_791
theorem cert21_793 : verify mark21 true (-1) 462 ⟨946537341930618431051520,952683163202444744657664⟩ 10=true :=
  by decide +kernel
theorem cert21_794 : verify mark21 true (-1) 462 ⟨950629917690108262208448,948599426699454891537792⟩ 9=true :=
  by decide +kernel
theorem cert21_795 : verify mark21 true (-1) 462 ⟨2053245512336482449216,2062084768836460486272⟩ 11=true :=
  join (by decide +kernel) rfl rfl cert21_793 cert21_794
theorem cert21_796 : verify mark21 true (-1) 462 ⟨2057630853470049196416,2057708899282015913472⟩ 10=true :=
  by decide +kernel
theorem cert21_797 : verify mark21 true (-1) 462 ⟨4453915366411289856,4463386945533464256⟩ 12=true :=
  join (by decide +kernel) rfl rfl cert21_795 cert21_796
theorem cert21_798 : verify mark21 true (-1) 462 ⟨2053157616082228670784,2062172286227549377728⟩ 10=true :=
  by decide +kernel
theorem cert21_799 : verify mark21 true (-1) 462 ⟨2057718560702745601584,2057621192459344578528⟩ 9=true :=
  by decide +kernel

end A256174Search
